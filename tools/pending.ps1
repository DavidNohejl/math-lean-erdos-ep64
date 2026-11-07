function Get-Pending($d, $files, $pre) {
    $X = if ($pre -eq "") { "-" } else { $pre }
    if ($files.Contains("p_$X.done")) { return 0 }
    if ($files.Contains("p_$X.split")) {
        $n = 0
        $kids = [System.IO.File]::ReadAllText("$d\p_$X.split") -split '\s+'
        foreach ($c in $kids) { if ($c) { $n += Get-Pending $d $files $c } }
        return $n
    }
    return 1
}

Get-ChildItem cache -Directory -Filter "*_L2.d" | ForEach-Object {
    $d    = $_.FullName
    $base = $d.Substring(0, $d.Length - 2)
    if (Test-Path "$base.done") { return }              # edge already finished
    $files = [System.Collections.Generic.HashSet[string]]::new()
    foreach ($f in [System.IO.Directory]::EnumerateFiles($d)) {
        [void]$files.Add([System.IO.Path]::GetFileName($f))
    }
    [pscustomobject]@{ Edge = $_.Name; Pending = (Get-Pending $d $files "") }
} | Sort-Object Pending -Descending | Format-Table -AutoSize