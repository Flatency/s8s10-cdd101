$ErrorActionPreference = "Stop"
$dir = Split-Path -Parent $MyInvocation.MyCommand.Path
$parent = Split-Path -Parent $dir
$build = Join-Path $dir "build"
New-Item -ItemType Directory -Force -Path $build | Out-Null

$exe = Join-Path $build "in4in_cuda_v18.exe"
$ptxlog = Join-Path $parent "ptxas_v18.log"
$json = Join-Path $parent "v18_cuda_bench_results.json"

Write-Host "=== Building IN4IN-HW v18 (sm_89, -O3, Highway #10+ GPU AVL-SLPRope fi4733(1..50) + Underflow-Coalesced SpineClause + lambda_pos Polarized Slicing + Live GPU H10+ OpNet Group O, /W4 /EHsc, LOCAL: 0) ==="
$cmd = 'call "C:\Program Files\Microsoft Visual Studio\2022\Community\VC\Auxiliary\Build\vcvars64.bat" >nul && cd /d "' + $dir + '" && nvcc -O3 -std=c++17 -arch=sm_89 --expt-relaxed-constexpr -Xptxas -v -Xcompiler "/W4 /EHsc" -Xlinker "/STACK:16777216" main.cu -o "build\in4in_cuda_v18.exe" 2>&1'
$buildOut = cmd /c $cmd
$buildRc = $LASTEXITCODE
$buildOut | Tee-Object -FilePath $ptxlog
if ($buildRc -ne 0) { throw "nvcc build failed with exit code $buildRc" }

Write-Host "`n=== Verifying cuobjdump Resource Usage (LOCAL: 0 Gate) ==="
$env:PATH = "C:\Program Files\NVIDIA GPU Computing Toolkit\CUDA\v12.8\bin;" + $env:PATH
$cuOut = & cuobjdump --dump-resource-usage $exe 2>&1
$cuRc = $LASTEXITCODE
$cuOut | Out-Host
"`n=== cuobjdump --dump-resource-usage ===" | Add-Content -Path $ptxlog
$cuOut | Add-Content -Path $ptxlog
if ($cuRc -ne 0) { throw "cuobjdump failed with exit code $cuRc" }

Write-Host "`n=== Running IN4IN-HW v18 on Real RTX 4080 (via $env:TEMP) ==="
$tmpExe = Join-Path $env:TEMP "in4in_cuda_v18.exe"
Copy-Item -Path $exe -Destination $tmpExe -Force
Push-Location $parent
try {
    & $tmpExe $json @args
    if ($LASTEXITCODE -ne 0) { throw "in4in_cuda_v18.exe failed with exit code $LASTEXITCODE" }
} finally {
    Pop-Location
}
