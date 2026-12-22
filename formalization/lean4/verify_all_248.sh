#!/usr/bin/env bash
set -euo pipefail

LEAN_EXE="${LEAN_EXE:-lean}"
LEAN_THREADS="${LEAN_THREADS:-2}"
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PKG_DIR="$SCRIPT_DIR/lean_pkg"
OUT_LIB="$PKG_DIR/build"

rm -rf "$OUT_LIB"
mkdir -p "$OUT_LIB"
INCLUDE_BRIDGE=0
INCLUDE_LAMPING=0
if [[ -n "${S8S10_UPSTREAM_LIB:-}" && -d "${S8S10_UPSTREAM_LIB}" ]]; then
  INCLUDE_BRIDGE=1
  if [[ -z "${S8S10_LAMPING_LIB:-}" ]]; then
    AUTO_LAMP="$(cd "$S8S10_UPSTREAM_LIB/../../.." && pwd)/packages/lamping/.lake/build/lib/lean"
    [[ -d "$AUTO_LAMP" ]] && S8S10_LAMPING_LIB="$AUTO_LAMP"
  fi
  if [[ -n "${S8S10_LAMPING_LIB:-}" && -d "${S8S10_LAMPING_LIB}" ]]; then
    export LEAN_PATH="${S8S10_UPSTREAM_LIB}:${S8S10_LAMPING_LIB}:$OUT_LIB"
    INCLUDE_LAMPING=1
  else
    export LEAN_PATH="${S8S10_UPSTREAM_LIB}:$OUT_LIB"
  fi
else
  export LEAN_PATH="$OUT_LIB"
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
  PolarityFlipParametricBounds
  AbsorbingCompAndLineageBounds
  FPlusReachableSLPBounds
  WeightedUFAndCertDAGBounds
  StratifiedBKHierarchy
  ClosedUTLCCutConcentration
  CellProbeChronogramAndRouting
  FPlusComplexityReductions
  MyhillNerodeBKQuotient
  FourLayerBoundsMaster
  ConcurrentIN4INSemantics
  NonAbelianFindHalveAlpha
  UTLCCatType3Boundary
  NonPeriodicSpineLaw
  NonUniformUpRayW3
  BRGOneBitAndUTLC
  PolyReconvergentWidthTheory
  CertSizeBypassBTotal
  BinSelInKernelW3
  UTLCCellProbeEscape
  UTLCAlgebraicClosure
  FlatSlabCTLIOIn4In
  BoxBoundaryDichotomy
  GoIContextNonResonance
  KirchhoffResonanceBarrier
  NestedConjWidthBoundary
  RopeLevelCertEval
  CrossCutCertSizeBound
  ReadWriteWireObstruction
  ModelW2VsW1Separation
  WeakMemGPUSlabCTLIO
  S8S10NoCommSelfResonance
  CanonicalSemWidthPolyRAM
  CompactMaterializationCertSize
  GoIFanCrossingInvariants
  BKWorkloadW2Separation
  CompressedWordCellProbeBounds
  S8S10BetaDriftNoDeepFF
  SameSlotNonEmptyCrossingLaw
  OnlineNonMirrorRopeBalance
  OnlineJezRecompressionPotential
  UTLCRoutingAbsorptionBarrier
  BFLWReachabilityObstruction
  FixedOrderSTLCNearLinearBK
  DynamicObservableBKQuotient
  OrbitJumpSubDAGNearLinear
  S8S10ReachableStrictFFInduction
  S8S10SameSlotOverlapInduction
  LogDHeightCompressedGrammar
  UTLCInfoPerStepDichotomy
  TightSubLogAndTwoSidedDisjLB
  PlanarBoxWindingTopologicalK
  UTLCCompensatedBetaSharpBoundary
  S8S10SharedDAGSelfAmpBarrier
  OneHoleContextTopTreeEval
  TopTreeOlogDGrammarConcat
  UnifiedUTLCPolyRAMBridge
  PolarizedBoxParenthesisDepthLaw
  BetaStrippingDiamondDepthLaw
  LogLogDepthQuasiPolyToPolyRAM
  LiftHomomorphic2DSLPTransducer
  OnlineMatrixSLPConcatPotential
  Layered2DSLPOnlineEvalLB
  GoIContextSemanticsSiblingBound
  BetaFirstNoStrippingInduction
  LinearLogicBoxResonanceBound
  DirectWsemSubadditivePotential
  DyadicSubtreeEndoTransducer
  SymbolicBitEvalAltS1Collapse
  AltS1ScheduleAndW1Hardness
  GlobalUTLCComplexityTightGap
  PolarizedBKMulticategory
  BreakpointCocycleAlgebra
  LadderQuotientCocycle
  DynamicAlgebraThompsonEmbed
  StaticGoIExecutionInvariance
  HOVisibilityWellBracketingBK
  StaticRzzZeroAndRcaBound
  CausalCollisionSpanLCDA
  DyadicUltrametricJetSheaf
  JointRelativeAffinePairEval
  GrammarCompressedPQNormalForm
  AltS1RelativeJetEntropyBound
  CrossNodeJetModelLowerBounds
  UTLCReachabilityResourceAlgebra
  TropicalPiecewiseAffineDuality
  ThompsonFMetricGrowthGeometry
  FourInvariantExactImplications
  IntersectionTypeCopyRankBK
  StratifiedFixpointPhaseTransition
  ConfluentDualPotentialRAM
  GrandUnifiedBKMathTheory
  StCASRedTeamAndDichotomy
  UnconditionalRcmZeroAndStrahler
  StaticGoIDynamicWBVAndStrahler
  TracedMulticategoryStrahlerObstruction
  AltS1FiberBundleAnatomy
  GlobalCrossNodeJetEval
  LoopJetMacroRecurrence
  GlobalAndRelLoopModelHierarchy
  TropicalSubadditiveStrahlerAlgebra
  MultiTypeCopyRankToStrahler
  StabilizerProductAndAnnCosetGeometry
  FiveLayerOptimalCostDecomposition
  LasVegasCrossNodeCanonicalization
  FlatSlabGPUKernelCorrectness
  CompleteBenchmarkComplexityTaxonomy
  SuperlinearGlobalJetRedTeam
  DeterministicOnlineBaseSpaceConjectureA
  PaperA_CertifiedSpecBlueprint
  Sprint36DungeonEndgameMaster
  OpenS8S10PathLegalityAttack
  PolarizedLambdaBoxTopology
  BohmApproximantCopyRankStCAS
  StCASPieceAdversarialBreaker
  BreakpointSupportIntervalAlgebra
  BFLWCopyTaxAndLowerBoundDuality
  DyadPrefixOnlineBreaker
  DyadPrefixPotentialConjectureA
  OnlineContextSLPU4Height
  ActiveCoreRedTeamBreaker
  PureFPlusReferenceOracleBridge
  ThompsonFGroupGeometryBK
  MyhillNerodeDynamicBKEntropy
  Sprint37DualSummitMaster
  OrientedStCASProof
  LiftedNonIdCrossBoxProof
  ExpCopyTaxQuasiPolyProof
  Boss1SurgicalFalsifier
  OneRunLoopCancelBreaker
  PiecewiseTreeSubDAGSharing
  OnlineMatrixSLPBKEngine
  GeometricHalfConjectureAProof
  GlobalDAGReassocBreaker
  MeetInMiddlePairDualization
  AltS1ScheduleInvarianceAudit
  ProofNoCaseANonIdAb0Beta
  ProofLogSelfSharingQuasiPoly
  ProofCommutatorBirthAlignment
  GenBirthPotentialQuinticProof
  LogBoundedEvenFeedbackProof
  ProofNoCaseATwoSubcases
  AltS1PointEvalLowerBound
  AltS1ReassocLowerBound
  AltS1HigherExponentEscalation
  StrictSupportLaminarProof
  PortQuotientAlignmentProof
  Type1CrossLoopEliminationProof
  Type2DoubleBetaEliminationProof
  Boss1SurvivingRoutesFalsifier
  Boss1DirectStepInductionBridge
  SemanticPMaxGrowthHunter
  SemanticBreakpointSumPotential
  SemanticLadderPieceCountProof
  SemanticQuotientStCASProof
  BelkBrownSemanticWidthProof
  SemanticPLadBoss1Trichotomy
  SemanticGemsFalsifier
  OscillationBoundImpliesPolyRAM
  OscillationSumPotential25Rules
  SemStCASBoundednessProof
  HierarchicalSLPPieceCountProof
  UnifiedSemanticBoss1Master
  ConjShSqFFLaserFalsifier
  S8S10NoFFSelfSquaring
  ConjShPolarityObstruction
  SemanticDiamondDepthHierarchy
  PSlpCompositionLawProof
  ClosedUTLCProvenanceBridge
  OrderCutsAutomataEquiv
  BetaFreeHybridSoundness
  AffineRunCutAutomata
  ATGMultiCutAndCodeBK
  InterfaceSeparationAndFusion
  ConcreteProjectedS8S10Machine
  TwoEndedTurnsAndAlphabetReuse
  HalfOverlapReachabilityAnalysis
  SLPGrammarCutAutomata
  ATGW1SortingAndBregmanBK
  ReachablePromiseRankAndFrontProbe
  DAGExternalPopAndWRangeBound
  OperationalSqFFAndQuotientDepth
  LocalRankSoundnessAndGramCut
  ClosedUTLCATGToW1Bridge
  ReachableOddHoleAndActiveFront
)
if [[ "$INCLUDE_BRIDGE" -eq 1 ]]; then
  MODULES+=(RAMCostCertificate Candidate101UpstreamBridge)
fi
if [[ "$INCLUDE_LAMPING" -eq 1 ]]; then
  MODULES+=(
    UpstreamW2AndB3Advance
    UpstreamB3FullClosure
    UpstreamO2O3NonVacuous
    UpstreamO1O4Advance
    UpstreamPureFPlusOracleBridge
    UpstreamO2O3KeyedCommBeta
    UpstreamO1O4GeneralDuplicating
    UpstreamPolMixOracleBisim
    UpstreamO2O3StackIndexedBeta
    UpstreamO1O4NonIdCommClosure
    UpstreamO2O3UnbalancedStackBeta
    UpstreamO1O4GlobalCommConfluence
    UpstreamPolMixCompressedRAM
    UpstreamO2O3ArgSelfNestedBeta
    UpstreamO4GeneralExpansionBridge
    UpstreamPolMixUniversalBisim
    UpstreamO1O2O3UnifiedContract
    UpstreamO2O3GlobalInvariantBridge
    UpstreamO4GeneralDupExpansion
    UpstreamPolMixGeneralBisim
    UpstreamO2O3UniversalClosure
    UpstreamO4ArbitraryContextClosure
    UpstreamPolMixUniversalClosure
    UpstreamO2O3SharpObligationAttack
    UpstreamPolMixFullStepClosure
    UpstreamO1O4GrandSlamContract
    UpstreamAllAppPlacementBridge
  )
fi

echo "Lean compiler: $("$LEAN_EXE" --version)"
for mod in "${MODULES[@]}"; do
  src="$PKG_DIR/$mod.lean"
  out="$OUT_LIB/$mod.olean"
  msg="$("$LEAN_EXE" -j "$LEAN_THREADS" -o "$out" "$src" 2>&1)"
  if [[ -n "$msg" ]]; then
    echo "$msg"
    echo "FAIL/WARNING on $mod" >&2
    exit 1
  fi
  echo "  [PASS] $mod"
done
echo "ALL ${#MODULES[@]}/${#MODULES[@]} MODULES VERIFIED CLEAN (0 errors, 0 warnings)."
