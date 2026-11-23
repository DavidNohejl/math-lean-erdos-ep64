param(
    [Parameter(Mandatory = $true, Position = 0)]
    [string]$TargetDir,

    [Parameter(Mandatory = $false)]
    [string]$WebhookUrl = "https://discord.com/api/webhooks/1566585838337265668/QoJ2-B_xUCYdWKo3mZXqW0c9WSchfGM6NUJGLlwEqr0HIkDnM1IeULgUvi_xKrOvGf_6"
)
# Anchor calculations base folder relative to /tools
$projectRoot = Resolve-Path (Join-Path $PSScriptRoot "..")
$calcBase    = Join-Path $projectRoot "calculations"
$rootedCache = Join-Path $calcBase "rooted\cache"
$cacheBase   = Join-Path $calcBase "cache"

# Strip .d if user included it, so we can test cleanly
$cleanName = $TargetDir -replace '\.d$', ''

# Check every plausible location
$candidatePaths = @(
    $TargetDir,
    "$TargetDir.d",
    (Join-Path $rootedCache $cleanName),
    (Join-Path $rootedCache "$cleanName.d"),
    (Join-Path $cacheBase $cleanName),
    (Join-Path $cacheBase "$cleanName.d"),
    (Join-Path $calcBase $cleanName),
    (Join-Path $calcBase "$cleanName.d"),
    (Join-Path $projectRoot "cache\$cleanName"),
    (Join-Path $projectRoot "cache\$cleanName.d")
)

$d = $candidatePaths | Where-Object { Test-Path $_ } | Select-Object -First 1

if (-not $d) {
    Write-Host "Tested search paths:" -ForegroundColor Red
    $candidatePaths | ForEach-Object { Write-Host "  - $_" -ForegroundColor DarkGray }
    Write-Error "Could not find folder for '$TargetDir'."
    exit 1
}

$d = (Resolve-Path $d).Path
$taskLabel = (Get-Item $d).BaseName
$script:MessageId = $null

Write-Host "Resolved path: $d" -ForegroundColor Green
function Send-Or-Update-Discord {
    param(
        [string]$Title,
        [int]$Done,
        [int]$Total,
        [double]$Pct,
        [int]$Pending,
        [int]$DeltaCount,
        [double]$DeltaSec,
        [int]$Color = 3447003 # Blue
    )
    
    $barLength = 15
    $filled = if ($Total -gt 0) { [Math]::Min($barLength, [Math]::Max(0, [Math]::Round(($Done / $Total) * $barLength))) } else { 0 }
    $unfilled = $barLength - $filled
    $bar = ("#" * $filled) + ("-" * $unfilled)

    $rateStr = if ($DeltaSec -gt 0 -and $DeltaCount -ge 0) {
        "{0:N1} items/s (+{1} in {2:N0}s)" -f ($DeltaCount / $DeltaSec), $DeltaCount, $DeltaSec
    } else {
        "N/A"
    }

    $embed = @{
        title = $Title
        color = $Color
        fields = @(
            @{ name = "Progress";     value = "[$bar] $Pct% ($Done / $Total)"; inline = $false },
            @{ name = "Pending";      value = "$Pending remaining";            inline = $true  },
            @{ name = "Delta / Rate"; value = $rateStr;                        inline = $true  },
            @{ name = "Last Updated"; value = (Get-Date).ToString("HH:mm:ss"); inline = $true  }
        )
    }

    $json = @{ embeds = @($embed) } | ConvertTo-Json -Depth 5
    $bodyBytes = [System.Text.Encoding]::UTF8.GetBytes($json)

    try {
        if (-not $script:MessageId) {
            $response = Invoke-RestMethod -Uri "$WebhookUrl`?wait=true" `
                                          -Method Post `
                                          -ContentType "application/json; charset=utf-8" `
                                          -Body $bodyBytes
            $script:MessageId = $response.id
        } else {
            Invoke-RestMethod -Uri "$WebhookUrl/messages/$($script:MessageId)" `
                              -Method Patch `
                              -ContentType "application/json; charset=utf-8" `
                              -Body $bodyBytes | Out-Null
        }
    } catch {
        Write-Warning "Discord webhook update failed: $_"
    }
}

$lastUpdateTime = [DateTime]::MinValue
$lastReportedDone = 0

Write-Host "Monitoring target: $d ($taskLabel)" -ForegroundColor Yellow

do {
    $splits = Get-ChildItem -Path $d -Filter "*.split" -File -ErrorAction SilentlyContinue
    $done   = (Get-ChildItem -Path $d -Filter "*.done" -File -ErrorAction SilentlyContinue).Count
    $total  = if ($splits) { 
        (($splits | ForEach-Object { [System.IO.File]::ReadAllLines($_.FullName).Count } | Measure-Object -Sum).Sum) - $splits.Count + 1 
    } else { 0 }
    $pending = [Math]::Max(0, $total - $done)
    $pct     = if ($total -gt 0) { [Math]::Round(($done / $total) * 100, 1) } else { 0 }
    
    $timestamp = (Get-Date).ToString("HH:mm:ss")
    Write-Host "[$timestamp] Completed: $done / $total | Pending: $pending ($pct%)" -ForegroundColor Cyan
    
    $now = Get-Date
    if (($now - $lastUpdateTime).TotalSeconds -ge 10 -and $total -gt 0) {
        $deltaItems = $done - $lastReportedDone
        $deltaSec   = if ($lastUpdateTime -ne [DateTime]::MinValue) { ($now - $lastUpdateTime).TotalSeconds } else { 0 }

        Send-Or-Update-Discord -Title "Task in Progress: $taskLabel" `
                               -Done $done `
                               -Total $total `
                               -Pct $pct `
                               -Pending $pending `
                               -DeltaCount $deltaItems `
                               -DeltaSec $deltaSec
                               
        $lastUpdateTime = $now
        $lastReportedDone = $done
    }
    
    if ($pending -gt 0) { Start-Sleep -Seconds 5 }
} while ($pending -gt 0)

$finalDuration = if ($lastUpdateTime -ne [DateTime]::MinValue) { ((Get-Date) - $lastUpdateTime).TotalSeconds } else { 0 }
$finalDelta = $done - $lastReportedDone

Write-Host "`nAll prefixes for $taskLabel finished! Assembling leaves..." -ForegroundColor Green
Send-Or-Update-Discord -Title " Completed: $taskLabel" `
                       -Done $done `
                       -Total $total `
                       -Pct 100 `
                       -Pending 0 `
                       -DeltaCount $finalDelta `
                       -DeltaSec $finalDuration `
                       -Color 5763719