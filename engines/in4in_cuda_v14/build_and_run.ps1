$ErrorActionPreference = "Stop"
$dir = Split-Path -Parent $MyInvocation.MyCommand.Path
$build = Join-Path $dir "build"
New-Item -ItemType Directory -Force -Path $build | Out-Null

$exe = Join-Path $build "in4in_cuda_v14.exe"
$json = Join-Path (Split-Path -Parent $dir) "v14_cuda_bench_results.json"

Write-Host "=== Building IN4IN-HW v14 (sm_89, -O3, Zero-Alloc Top-Down LCP + FixesGeOne + Highway #4 CombOrbitJump + Group K CascUTLC_BF, /W4 /EHsc, LOCAL: 0) ==="
$cmd = 'call "C:\Program Files\Microsoft Visual Studio\2022\Community\VC\Auxiliary\Build\vcvars64.bat" >nul && cd /d "' + $dir + '" && nvcc -O3 -std=c++17 -arch=sm_89 --expt-relaxed-constexpr -Xptxas -v -Xcompiler "/W4 /EHsc" -Xlinker "/STACK:16777216" main.cu -o "build\in4in_cuda_v14.exe"'
cmd /c $cmd
if ($LASTEXITCODE -ne 0) { throw "nvcc build failed with exit code $LASTEXITCODE" }

Write-Host "`n=== Verifying cuobjdump Resource Usage (LOCAL: 0 Gate) ==="
& cuobjdump --dump-resource-usage $exe
if ($LASTEXITCODE -ne 0) { throw "cuobjdump failed with exit code $LASTEXITCODE" }

Write-Host "`n=== Running IN4IN-HW v14 on Real RTX 4080 ==="
$env:PATH = "C:\Program Files\NVIDIA GPU Computing Toolkit\CUDA\v12.8\bin;" + $env:PATH
& $exe $json @args
if ($LASTEXITCODE -ne 0) { throw "in4in_cuda_v14.exe failed with exit code $LASTEXITCODE" }
