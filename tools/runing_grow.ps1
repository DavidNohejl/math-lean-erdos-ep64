Get-CimInstance Win32_Process -Filter "Name = 'grow_root.exe'" | ForEach-Object {
     $cmd = $_.CommandLine
     $prefix = if ($cmd -match 'p_([0-9\.]+)\.leaves') { $matches[1] } else { 'root' }
     [PSCustomObject]@{
         PID        = $_.ProcessId
         Prefix     = $prefix
         Depth      = ($prefix -split '\.').Count
         ElapsedSec = [Math]::Round(((Get-Date) - $_.CreationDate).TotalSeconds, 1)
     }
 } | Sort-Object ElapsedSec -Descending | Format-Table -AutoSize