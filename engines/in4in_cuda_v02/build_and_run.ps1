# Candidate 101 (s8s10-cdd101) -- Sprint 29 Track 29J
# Build & Execute Full-Device Zero-Host-Roundtrip CUDA `IN4IN-HW v0.2` on RTX 4080
$ErrorActionPreference = "Stop"

$dir = Split-Path -Parent $MyInvocation.MyCommand.Path
$vcvars = "C:\Program Files\Microsoft Visual Studio\2022\Community\VC\Auxiliary\Build\vcvars64.bat"
$cmd = "call `"$vcvars`" >nul && cd /d `"$dir`" && nvcc -O3 -std=c++17 -arch=sm_89 --expt-relaxed-constexpr -Xptxas -dlcm=cg -Xcompiler `"/W4 /EHsc`" main.cu -o in4in_full_device_v02.exe"

Write-Host "[Build] $cmd"
cmd.exe /c $cmd
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

Write-Host "[Run] Executing in4in_full_device_v02.exe on local RTX 4080..."
Push-Location $dir
& .\in4in_full_device_v02.exe rtx4080_v02_results.json
$rc = $LASTEXITCODE
Pop-Location
exit $rc
