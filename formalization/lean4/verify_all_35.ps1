param(
    [string]$LeanExe = "",
    [string]$UpstreamS8S10Lib = ""
)
$ErrorActionPreference = "Stop"

if (-not $LeanExe) {
    $elanDefault = Join-Path $env:USERPROFILE ".elan\toolchains\leanprover--lean4---v4.24.0\bin\lean.exe"
    if (Test-Path $elanDefault) {
        $LeanExe = $elanDefault
    } else {
        $cmd = $null
        try { $cmd = Get-Command lean -ErrorAction SilentlyContinue } catch {}
        if ($cmd) {
            $LeanExe = $cmd.Source
        } else {
            throw "Lean 4.24.0 not found. Pass -LeanExe <path> or install leanprover/lean4:v4.24.0 via elan."
        }
    }
}

$scriptDir = Split-Path -Parent $MyInvocation.MyCommand.Path
$pkgDir = Join-Path $scriptDir "lean_pkg"
$outLib = Join-Path $pkgDir "build"

if (Test-Path $outLib) { Remove-Item -Recurse -Force $outLib }
New-Item -ItemType Directory -Force -Path $outLib | Out-Null

if ($UpstreamS8S10Lib -and (Test-Path $UpstreamS8S10Lib)) {
    $env:LEAN_PATH = $UpstreamS8S10Lib + ";" + $outLib
    $includeBridge = $true
} else {
    $env:LEAN_PATH = $outLib
    $includeBridge = $false
}

$modules = @(
    "ForestDAGSubadditivity",
    "LazyDyadicTropical",
    "TSafeSoundness",
    "BipolarAF10TagCertificate",
    "Proto52HybridSoundness",
    "UnifiedSafeRopeSoundness",
    "PatriciaBitAltRank",
    "LambdascopeFPlusSoundness",
    "FixedCacheIdempotency",
    "BranchSkeletonF2Bound",
    "PureFPlus10TagAndSafeEta",
    "EngineOptsSoundness",
    "ThompsonAbelianizationAndGrafting",
    "KirchhoffAndDynCloneSoundness",
    "BKAlgebraBounds",
    "Track1InfoBounds",
    "BKModelHierarchySpec",
    "Addendum2Synthesis",
    "CausalCopyTax",
    "Wave2BreakthroughSpec",
    "RAMPotentialAndEffectiveBranch",
    "CommComplexityAndDynObsEquiv",
    "Wave3CommBounds",
    "TransportCertKernel",
    "CertifiedTraceWitnesses",
    "BidirectionalApartAndDeque",
    "SnapshotCutWidthBounds",
    "PolySatSoundnessAndAllLAPP",
    "Wave4AllLappPolyRAM",
    "Wave4PolySatComplexity",
    "Wave4MonoInjBounds",
    "SLPEqAndTransportBounds",
    "S0WordWidthAndLengthBarrier",
    "SLPEqPITAndRecompressionBounds"
)
if ($includeBridge) {
    $modules += "RAMCostCertificate"
}

$leanVer = (& $LeanExe --version 2>&1 | Out-String).Trim()
Write-Host "Lean compiler: $leanVer"
if ($includeBridge) {
    Write-Host "=== Compiling ALL 35/35 Lean 4 modules (34 standalone + RAMCostCertificate bridge) ==="
} else {
    Write-Host "=== Compiling 34/34 standalone Lean 4 modules (pass -UpstreamS8S10Lib <path> to also compile RAMCostCertificate) ==="
}

$totalLines = 0
$totalPub = 0
$totalPriv = 0
$totalSec = 0.0

foreach ($mod in $modules) {
    $src = Join-Path $pkgDir ($mod + ".lean")
    $olean = Join-Path $outLib ($mod + ".olean")
    $lines = ([System.IO.File]::ReadAllLines($src)).Length
    $pub = (Select-String -Path $src -Pattern "^\s*(@\[.*\]\s*)?(theorem|lemma)\s+").Count
    $priv = (Select-String -Path $src -Pattern "^\s*private\s+(@\[.*\]\s*)?(theorem|lemma)\s+").Count
    $raw = [System.IO.File]::ReadAllText($src)
    $noBlock = [System.Text.RegularExpressions.Regex]::Replace($raw, "/-[\s\S]*?-/", "")
    $noLine = [System.Text.RegularExpressions.Regex]::Replace($noBlock, "--[^\r\n]*", "")
    $axioms = ([System.Text.RegularExpressions.Regex]::Matches($noLine, "(?m)^\s*axiom\s+")).Count
    $sorries = ([System.Text.RegularExpressions.Regex]::Matches($noLine, "\bsorry\b")).Count

    if ($axioms -gt 0 -or $sorries -gt 0) {
        throw "Audit failed on ${mod}: axioms=$axioms, sorry=$sorries"
    }

    $sw = [System.Diagnostics.Stopwatch]::StartNew()
    $out = (& $LeanExe -o $olean $src 2>&1 | Out-String)
    $exit = $LASTEXITCODE
    $sw.Stop()

    if ($exit -ne 0 -or $out.Trim().Length -gt 0) {
        Write-Host $out
        throw "Compilation failed or emitted warnings on ${mod} (exit=$exit)"
    }

    $sec = [math]::Round($sw.Elapsed.TotalSeconds, 2)
    $totalLines += $lines
    $totalPub += $pub
    $totalPriv += $priv
    $totalSec += $sec
    Write-Host ("  [PASS] {0,-34} | {1,5} lines | {2,3} pub (+{3,2} priv) | {4,5}s" -f $mod, $lines, $pub, $priv, $sec)
}

Write-Host ""
Write-Host ("ALL {0}/{0} MODULES VERIFIED CLEAN: {1} lines, {2} public theorems ({3} total), 0 errors, 0 warnings, 0 sorry, 0 custom axioms ({4}s)." -f $modules.Count, $totalLines, $totalPub, ($totalPub + $totalPriv), [math]::Round($totalSec, 2))
