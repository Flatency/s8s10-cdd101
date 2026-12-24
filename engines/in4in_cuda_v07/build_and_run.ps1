# Candidate 101 (s8s10-cdd101) -- Sprint 54 Track 54F
# Build & Execute Full-Device Zero-Host-Roundtrip CUDA `IN4IN-HW v0.7` (`JumpRope` + `RtHead::sym_mask` + Zero-Load Affine `RwNode`) on RTX 4080
$ErrorActionPreference = "Stop"

$dir = Split-Path -Parent $MyInvocation.MyCommand.Path
$buildDir = Join-Path $dir "build"
New-Item -ItemType Directory -Force $buildDir | Out-Null
$vcvars = "C:\Program Files\Microsoft Visual Studio\2022\Community\VC\Auxiliary\Build\vcvars64.bat"
$exe = Join-Path $buildDir "in4in_full_device_v07.exe"
$cmd = "call `"$vcvars`" >nul && cd /d `"$dir`" && nvcc -O3 -std=c++17 -arch=sm_89 --expt-relaxed-constexpr -Xptxas -dlcm=cg -Xcompiler `"/W4 /EHsc`" -Xlinker `"/STACK:16777216`" main.cu -o `"$exe`""

Write-Host "[Build] $cmd"
cmd.exe /c $cmd
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

Write-Host "[Run] Executing in4in_full_device_v07.exe on local RTX 4080..."
Push-Location $dir
& $exe (Join-Path $buildDir "rtx4080_v07_results.json")
$rc = $LASTEXITCODE
Pop-Location
exit $rc
