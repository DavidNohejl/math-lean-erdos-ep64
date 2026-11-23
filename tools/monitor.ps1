# monitor.ps1 - progress monitor for runall_v4.py (reads cache\status.json; does not scan the cache folder)
#
# Setup (do NOT hard-code the webhook in this file):
#   $env:DISCORD_WEBHOOK = "https://discord.com/api/webhooks/<id>/<token>"   # create a NEW webhook; revoke the old one
# Run:
#   .\monitor.ps1                       # console only if DISCORD_WEBHOOK is unset
#   .\monitor.ps1 -StatusFile C:\dev\math\lean\erdos-ep-64\calculations\cache\status.json
#
# Discord: ONE message that is edited in place, plus separate (pinging) messages only for events:
#   edge finished, progress stalled, errors appeared, runner stopped updating, phase change, done.
param(
    [string]$StatusFile = (Join-Path $PSScriptRoot "..\calculations\rooted\cache\status.json"),
    [string]$WebhookUrl = $env:DISCORD_WEBHOOK,
    [int]$IntervalSec   = 10,
    [int]$WindowMinutes = 15,    # rolling window for short-term worker throughput
    [int]$StallMinutes  = 10,    # no change in finished-job counters for this long => "stalled" event
    [int]$StaleSeconds  = 120    # status.json older than this => runner not updating
)

$script:MessageId = $null

function Read-Status {
    for ($i = 0; $i -lt 3; $i++) {
        try { return (Get-Content -Raw -Path $StatusFile -ErrorAction Stop | ConvertFrom-Json) }
        catch { Start-Sleep -Milliseconds 300 }
    }
    return $null
}

function Format-Span([double]$sec) {
    if ($sec -lt 0 -or [double]::IsNaN($sec) -or [double]::IsInfinity($sec)) { return "n/a" }
    $t = [TimeSpan]::FromSeconds($sec)
    if ($t.TotalHours -ge 1) { return ("{0}h {1:00}m" -f [int][Math]::Floor($t.TotalHours), $t.Minutes) }
    return ("{0}m {1:00}s" -f $t.Minutes, $t.Seconds)
}

function Post-Discord($Embed, [switch]$NewMessage) {
    if (-not $WebhookUrl) { return }
    $bytes = [Text.Encoding]::UTF8.GetBytes((@{ embeds = @($Embed) } | ConvertTo-Json -Depth 6))
    try {
        if ($NewMessage -or -not $script:MessageId) {
            $r = Invoke-RestMethod -Uri "$WebhookUrl`?wait=true" -Method Post -ContentType "application/json; charset=utf-8" -Body $bytes
            if (-not $NewMessage) { $script:MessageId = $r.id }
        } else {
            Invoke-RestMethod -Uri "$WebhookUrl/messages/$($script:MessageId)" -Method Patch -ContentType "application/json; charset=utf-8" -Body $bytes | Out-Null
        }
    } catch { Write-Warning "Discord update failed: $($_.Exception.Message)" }
}

function Notify([string]$Title, [string]$Text, [int]$Color) {
    Write-Host "`n*** $Title - $Text" -ForegroundColor Yellow
    Post-Discord @{ title = $Title; description = $Text; color = $Color } -NewMessage
}

$BLUE = 3447003; $ORANGE = 15105570; $RED = 15548997; $GREEN = 5763719
$hist = New-Object System.Collections.Generic.Queue[object]    # (T, Done) samples of completed jobs
$prev = $null
$lastProgressAt = Get-Date
$stallNotified = $false; $staleNotified = $false

while ($true) {
    $s = Read-Status
    if (-not $s) { Write-Host "waiting for $StatusFile ..." ; Start-Sleep -Seconds $IntervalSec; continue }
    $now   = Get-Date
    $age   = ([DateTimeOffset]::UtcNow.ToUnixTimeMilliseconds() / 1000.0) - [double]$s.ts
    $totalPending = [int]$s.pending_edge + [int]$s.pending_later
    
    # Total completed attempts (monotonic - never decreases with splits)
    $tmoRun = if ($null -ne $s.timeouts_run) { [int]$s.timeouts_run } else { 0 }
    $tmoSplit = if ($null -ne $s.timeouts_split) { [int]$s.timeouts_split } else { 0 }
    $tmoTotal = $tmoRun + $tmoSplit
    $finishedJobs = [int]$s.runs_ok + [int]$s.splits_ok
    $totalAttemptsDone = $finishedJobs + $tmoTotal

    # ---- 1. Overall Macro ETA (Edge-based) ----
    $overallEta = "n/a"
    $edgesDone = [int]$s.edges_done
    $edgesTotal = [int]$s.edges_total
    $elapsedSec = [double]$s.elapsed
    if ($edgesDone -gt 0 -and $elapsedSec -gt 0) {
        $secPerEdge = $elapsedSec / $edgesDone
        $remEdges = [Math]::Max(0, ($edgesTotal - $edgesDone))
        $overallEta = Format-Span ($secPerEdge * $remEdges)
    }

    # ---- 2. Worker Throughput (Jobs/sec over Window) & Local Drain ETA ----
    $hist.Enqueue([pscustomobject]@{ T = $now; Done = $totalAttemptsDone })
    while ($hist.Count -gt 1 -and ($now - $hist.Peek().T).TotalSeconds -gt ($WindowMinutes * 60)) { [void]$hist.Dequeue() }
    $first = $hist.Peek(); $dt = ($now - $first.T).TotalSeconds
    
    $throughput = $null
    $edgeDrainEta = "measuring..."
    if ($dt -ge 30) {
        $throughput = ($totalAttemptsDone - $first.Done) / $dt
    } elseif ($elapsedSec -gt 0) {
        # Fallback to cumulative run average while window warms up
        $throughput = $totalAttemptsDone / $elapsedSec
    }

    if ($null -ne $throughput -and $throughput -gt 0) {
        # Terminal completion ratio (fraction of jobs that don't branch further)
        $termRatio = if ($totalAttemptsDone -gt 0) { [double][int]$s.runs_ok / $totalAttemptsDone } else { 0.8 }
        # Expansion factor accounting for ~10-20% split overhead
        $multiplier = if ($termRatio -gt 0.2) { [Math]::Min(2.0, 1.0 / $termRatio) } else { 1.25 }
        $edgeDrainEta = Format-Span (([int]$s.pending_edge * $multiplier) / $throughput)
    }

    $rateStr = if ($null -ne $throughput) { "{0:N2} j/s" -f $throughput } else { "n/a" }
    $tmoPct  = if ($totalAttemptsDone -gt 0) { [Math]::Round(100.0 * $tmoTotal / $totalAttemptsDone, 0) } else { 0 }
    $elapsed = Format-Span $elapsedSec

    # ---- console: one line, overwritten ----
    $line = "[{0}] {1} | edges {2}/{3} (ETA {4}) | edge pend {5} (~{6}) | rate {7} | run {8} q {9} | tmo {10}% | err {11}" -f `
        $now.ToString("HH:mm:ss"), $s.phase, $edgesDone, $edgesTotal, $overallEta, `
        $s.pending_edge, $edgeDrainEta, $rateStr, $s.running, $s.queued, $tmoPct, $s.errors
    Write-Host ("`r" + $line.PadRight(150)) -NoNewline

    # ---- events ----
    if ($prev) {
        if ($edgesDone -gt [int]$prev.edges_done) {
            Notify "Edge finished ($edgesDone/$edgesTotal)" "Total pending $totalPending. Overall ETA $overallEta. Elapsed $elapsed." $GREEN
        }
        if ([int]$s.errors -gt [int]$prev.errors) {
            Notify "Errors in $($s.current_edge)" "$($s.errors) job error(s) so far - check the console of runall." $RED
        }
        if ($s.phase -ne $prev.phase -and $s.phase -ne "done") {
            Notify "Phase: $($s.phase)" "Elapsed $elapsed." $BLUE
        }
    }
    if ($prev -and ($totalAttemptsDone -ne ([int]$prev.runs_ok + [int]$prev.splits_ok + [int]$prev.timeouts_run + [int]$prev.timeouts_split))) {
        $lastProgressAt = $now; $stallNotified = $false
    }
    $stalled = (($now - $lastProgressAt).TotalMinutes -ge $StallMinutes) -and $s.phase -ne "done"
    if ($stalled -and -not $stallNotified) {
        Notify "STALLED: $($s.current_edge)" "No job finished for $StallMinutes min. Pending $totalPending." $ORANGE
        $stallNotified = $true
    }
    if ($age -gt $StaleSeconds -and $s.phase -ne "done") {
        if (-not $staleNotified) { Notify "Runner not updating" "status.json is $([int]$age)s old. runall may have crashed or the machine slept." $RED; $staleNotified = $true }
    } else { $staleNotified = $false }

    # ---- the one edited status message ----
    $color = if ($stalled) { $ORANGE } else { $BLUE }
    if ($s.phase -eq "done") { $color = $GREEN }
    $embed = @{
        title  = "runall: $($s.phase)"
        color  = $color
        fields = @(
            @{ name = "Current edge";     value = "$($s.current_edge)";                                                        inline = $false },
            @{ name = "Edges";            value = "$edgesDone / $edgesTotal done  ->  ETA $overallEta";                       inline = $true  },
            @{ name = "Current Edge Queue"; value = "$($s.pending_edge) pending (~$edgeDrainEta to drain)";                    inline = $true  },
            @{ name = "Worker Throughput";value = "$rateStr ($($s.running) active, $($s.queued) queued)";                      inline = $true  },
            @{ name = "Timeouts";         value = "$tmoTotal ($tmoPct% of jobs) - wasted CPU ~ $([int]($tmoTotal * [int]$s.jobtime / 60)) core-min"; inline = $true },
            @{ name = "Elapsed";          value = $elapsed;                                                                    inline = $true  }
        )
        footer = @{ text = "updated " + $now.ToString("HH:mm:ss") }
    }
    Post-Discord $embed

    if ($s.phase -eq "done") {
        Write-Host ""
        Notify "runall finished" "All edges enumerated and scored in $elapsed." $GREEN
        break
    }
    $prev = $s
    Start-Sleep -Seconds $IntervalSec
}
