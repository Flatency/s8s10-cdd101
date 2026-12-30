$ErrorActionPreference = "Stop"
$dir = Split-Path -Parent $MyInvocation.MyCommand.Path
$parent = Split-Path -Parent $dir
$build = Join-Path $dir "build"
New-Item -ItemType Directory -Force -Path $build | Out-Null

$exe = Join-Path $build "in4in_cuda_v16.exe"
$ptxlog = Join-Path $parent "ptxas_v16.log"
$json = Join-Path $parent "v16_cuda_bench_results.json"

Write-Host "=== Building IN4IN-HW v16 (sm_89, -O3, 70C1 O(1) P0_R1 Double-Squeeze + 70B1 High-Ray Oracle & d_max=1 Psi-Coboundary + 69G3 FixedGermJump + Highway #6 BandSLP + Group M, /W4 /EHsc, LOCAL: 0) ==="
$cmd = 'call "C:\Program Files\Microsoft Visual Studio\2022\Community\VC\Auxiliary\Build\vcvars64.bat" >nul && cd /d "' + $dir + '" && nvcc -O3 -std=c++17 -arch=sm_89 --expt-relaxed-constexpr -Xptxas -v -Xcompiler "/W4 /EHsc" -Xlinker "/STACK:16777216" main.cu -o "build\in4in_cuda_v16.exe" 2>&1'
$buildOut = cmd /c $cmd
$buildRc = $LASTEXITCODE
$buildOut | Tee-Object -FilePath $ptxlog
if ($buildRc -ne 0) { throw "nvcc build failed with exit code $buildRc" }

Write-Host "`n=== Verifying cuobjdump Resource Usage (LOCAL: 0 Gate) ==="
$cuOut = & cuobjdump --dump-resource-usage $exe 2>&1
$cuRc = $LASTEXITCODE
$cuOut | Out-Host
"`n=== cuobjdump --dump-resource-usage ===" | Add-Content -Path $ptxlog
$cuOut | Add-Content -Path $ptxlog
if ($cuRc -ne 0) { throw "cuobjdump failed with exit code $cuRc" }

Write-Host "`n=== Running IN4IN-HW v16 on Real RTX 4080 ==="
$env:PATH = "C:\Program Files\NVIDIA GPU Computing Toolkit\CUDA\v12.8\bin;" + $env:PATH
Push-Location $parent
try {
    & $exe $json @args
    if ($LASTEXITCODE -ne 0) { throw "in4in_cuda_v16.exe failed with exit code $LASTEXITCODE" }
} finally {
    Pop-Location
}
