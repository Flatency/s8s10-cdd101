#!/usr/bin/env bash
set -euo pipefail

LEAN_EXE="${LEAN_EXE:-lean}"
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PKG_DIR="$SCRIPT_DIR/lean_pkg"
OUT_LIB="$PKG_DIR/build"

rm -rf "$OUT_LIB"
mkdir -p "$OUT_LIB"
if [[ -n "${S8S10_UPSTREAM_LIB:-}" && -d "${S8S10_UPSTREAM_LIB}" ]]; then
  export LEAN_PATH="${S8S10_UPSTREAM_LIB}:$OUT_LIB"
  INCLUDE_BRIDGE=1
else
  export LEAN_PATH="$OUT_LIB"
  INCLUDE_BRIDGE=0
fi

MODULES=(
  ForestDAGSubadditivity
  LazyDyadicTropical
  TSafeSoundness
  BipolarAF10TagCertificate
  Proto52HybridSoundness
  UnifiedSafeRopeSoundness
  PatriciaBitAltRank
  LambdascopeFPlusSoundness
  FixedCacheIdempotency
  BranchSkeletonF2Bound
  PureFPlus10TagAndSafeEta
  EngineOptsSoundness
  ThompsonAbelianizationAndGrafting
  KirchhoffAndDynCloneSoundness
  BKAlgebraBounds
  Track1InfoBounds
  BKModelHierarchySpec
  Addendum2Synthesis
  CausalCopyTax
  Wave2BreakthroughSpec
  RAMPotentialAndEffectiveBranch
  CommComplexityAndDynObsEquiv
  Wave3CommBounds
  TransportCertKernel
  CertifiedTraceWitnesses
  BidirectionalApartAndDeque
  SnapshotCutWidthBounds
  PolySatSoundnessAndAllLAPP
  Wave4AllLappPolyRAM
  Wave4PolySatComplexity
  Wave4MonoInjBounds
  SLPEqAndTransportBounds
  S0WordWidthAndLengthBarrier
  SLPEqPITAndRecompressionBounds
)
if [[ "$INCLUDE_BRIDGE" -eq 1 ]]; then
  MODULES+=(RAMCostCertificate)
fi

echo "Lean compiler: $("$LEAN_EXE" --version)"
for mod in "${MODULES[@]}"; do
  src="$PKG_DIR/$mod.lean"
  out="$OUT_LIB/$mod.olean"
  msg="$("$LEAN_EXE" -o "$out" "$src" 2>&1)"
  if [[ -n "$msg" ]]; then
    echo "$msg"
    echo "FAIL/WARNING on $mod" >&2
    exit 1
  fi
  echo "  [PASS] $mod"
done
echo "ALL ${#MODULES[@]}/${#MODULES[@]} MODULES VERIFIED CLEAN (0 errors, 0 warnings)."
