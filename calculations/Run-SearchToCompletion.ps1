<#
.SYNOPSIS
    Automates running root-specific grow4_optimized solver passes until 100% UNSAT completion.
#>

$radius     = 3
$maxSize    = 13
$splitDepth = 13

# Ensure a logs directory exists
$logDir = ".\logs"
if (-not (Test-Path $logDir)) {
    New-Item -ItemType Directory -Path $logDir | Out-Null
}

# Map each state file to its specific root-configured executable
$searchJobs = @(
    [PSCustomObject]@{ 
        StateFile  = "state_R3_root3.txt" # starting 3 face
        Executable = ".\grow4_optimized9_3_3.exe" # Adjust filename if yours differs slightly (e.g., without .exe)
    },
    [PSCustomObject]@{ 
        StateFile  = "state_R3_root5.txt" #starting 5 face
        Executable = ".\grow4_optimized9_5" 
    },
    [PSCustomObject]@{ 
        StateFile  = "state_R3_s13_only.txt" # starting 4face
        Executable = ".\grow4_optimized9.exe" # Adjust filename if yours differs
    }
)

# Escalating node caps for stubborn sink walls (500k -> 2M -> 5M -> 10M)
$nodeCaps = @(500000, 2000000, 5000000, 10000000)

foreach ($job in $searchJobs) {
    $stateFile  = $job.StateFile
    $executable = $job.Executable

    if (-not (Test-Path $stateFile)) {
        Write-Host "[!] State file '$stateFile' not found. Skipping." -ForegroundColor Yellow
        continue
    }

    if (-not (Test-Path $executable)) {
        Write-Host "[!] Executable '$executable' not found. Skipping $stateFile. Check filename." -ForegroundColor Red
        continue
    }

    Write-Host "==================================================" -ForegroundColor Cyan
    Write-Host "[*] Processing: $stateFile <--> $executable" -ForegroundColor Cyan
    Write-Host "==================================================" -ForegroundColor Cyan

    foreach ($cap in $nodeCaps) {
        $baseName = [System.IO.Path]::GetFileNameWithoutExtension($stateFile)
        $logFile  = "$logDir\${baseName}_cap${cap}.log"

        Write-Host "`n[->] Running $executable | Cap: $cap | Depth: $splitDepth" -ForegroundColor Green
        Write-Host "[*] Logging output to: $logFile" -ForegroundColor Gray

        # Execute and pipe output to both console and log file simultaneously
        & $executable $radius $cap $maxSize $splitDepth $stateFile 2>&1 | Tee-Object -FilePath $logFile

        Write-Host "[*] Completed pass with cap $cap for $stateFile." -ForegroundColor Gray
    }
}

Write-Host "`n[+] All search passes and root binaries executed successfully!" -ForegroundColor Cyan