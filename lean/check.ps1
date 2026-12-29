<#
Run the Lake build. With -LocalRoot, reuse a separate Lean distribution
and an already populated mathlib checkout without copying them into the project.
With -Replay, recheck the project declarations in a fresh kernel environment.
#>
param([string] $LocalRoot, [switch] $Replay)
$ErrorActionPreference = 'Stop'
Push-Location -LiteralPath $PSScriptRoot
$originalPath = $env:PATH
try {
    if (-not $LocalRoot) {
        $lake = 'lake'
        $options = @()
    } else {
        $root = (Resolve-Path -LiteralPath $LocalRoot).Path
        $version = (Get-Content -Raw lean-toolchain).Trim().Split(':')[-1].TrimStart('v')
        $bin = Join-Path $root "lean-$version-windows\bin"
        $env:PATH = "$bin;$originalPath"
        $mathlib = Join-Path $root 'mathlib'
        $manifest = Get-Content -Raw lake-manifest.json | ConvertFrom-Json
        $packages = foreach ($entry in $manifest.packages) {
            $dir = if ($entry.name -eq 'mathlib') {
                $mathlib
            } else {
                Join-Path $mathlib ".lake\packages\$($entry.name)"
            }
            $revision = & git -C $dir rev-parse HEAD
            if ($LASTEXITCODE -ne 0 -or $revision -ne $entry.rev) {
                throw "Local $($entry.name) does not match the pinned revision."
            }
            @{
                name = $entry.name
                configFile = $entry.configFile
                inherited = $entry.inherited
                type = 'path'
                dir = $dir
            }
        }
        $json = @{version = $manifest.version; packages = $packages} | ConvertTo-Json -Depth 6
        $build = New-Item -ItemType Directory -Path '.lake' -Force
        $paths = Join-Path $build.FullName 'local-paths.json'
        [System.IO.File]::WriteAllText($paths, $json)
        $lake = Join-Path $bin 'lake.exe'
        $options = @("--packages=$paths", "--no-cache")
    }
    & $lake @options build
    if ($LASTEXITCODE -ne 0) { throw 'Lean build failed.' }
    if ($Replay) {
        & $lake @options env lean -j1 --run tools/Replay.lean --dependencies
        if ($LASTEXITCODE -ne 0) { throw 'Lean kernel replay failed.' }
    }
} finally {
    $env:PATH = $originalPath
    Pop-Location
}
