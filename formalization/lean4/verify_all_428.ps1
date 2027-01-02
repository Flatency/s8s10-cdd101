param(
    [string]$LeanExe = "",
    [string]$UpstreamS8S10Lib = "",
    [string]$UpstreamLampingLib = "",
    [int]$Threads = 2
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

$includeBridge = $false
$includeLampingBridge = $false
if ($UpstreamS8S10Lib -and (Test-Path $UpstreamS8S10Lib)) {
    $includeBridge = $true
    if (-not $UpstreamLampingLib) {
        $lakeDir = Split-Path -Parent (Split-Path -Parent (Split-Path -Parent $UpstreamS8S10Lib))
        $autoLamp = Join-Path $lakeDir "packages\lamping\.lake\build\lib\lean"
        if (Test-Path $autoLamp) { $UpstreamLampingLib = $autoLamp }
    }
    if ($UpstreamLampingLib -and (Test-Path $UpstreamLampingLib)) {
        $env:LEAN_PATH = $UpstreamS8S10Lib + ";" + $UpstreamLampingLib + ";" + $outLib
        $includeLampingBridge = $true
    } else {
        $env:LEAN_PATH = $UpstreamS8S10Lib + ";" + $outLib
    }
} else {
    $env:LEAN_PATH = $outLib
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
    "SLPEqPITAndRecompressionBounds",
    "PolarityFlipParametricBounds",
    "AbsorbingCompAndLineageBounds",
    "FPlusReachableSLPBounds",
    "WeightedUFAndCertDAGBounds",
    "StratifiedBKHierarchy",
    "ClosedUTLCCutConcentration",
    "CellProbeChronogramAndRouting",
    "FPlusComplexityReductions",
    "MyhillNerodeBKQuotient",
    "FourLayerBoundsMaster",
    "ConcurrentIN4INSemantics",
    "NonAbelianFindHalveAlpha",
    "UTLCCatType3Boundary",
    "NonPeriodicSpineLaw",
    "NonUniformUpRayW3",
    "BRGOneBitAndUTLC",
    "PolyReconvergentWidthTheory",
    "CertSizeBypassBTotal",
    "BinSelInKernelW3",
    "UTLCCellProbeEscape",
    "UTLCAlgebraicClosure",
    "FlatSlabCTLIOIn4In",
    "BoxBoundaryDichotomy",
    "GoIContextNonResonance",
    "KirchhoffResonanceBarrier",
    "NestedConjWidthBoundary",
    "RopeLevelCertEval",
    "CrossCutCertSizeBound",
    "ReadWriteWireObstruction",
    "ModelW2VsW1Separation",
    "WeakMemGPUSlabCTLIO",
    "S8S10NoCommSelfResonance",
    "CanonicalSemWidthPolyRAM",
    "CompactMaterializationCertSize",
    "GoIFanCrossingInvariants",
    "BKWorkloadW2Separation",
    "CompressedWordCellProbeBounds",
    "S8S10BetaDriftNoDeepFF",
    "SameSlotNonEmptyCrossingLaw",
    "OnlineNonMirrorRopeBalance",
    "OnlineJezRecompressionPotential",
    "UTLCRoutingAbsorptionBarrier",
    "BFLWReachabilityObstruction",
    "FixedOrderSTLCNearLinearBK",
    "DynamicObservableBKQuotient",
    "OrbitJumpSubDAGNearLinear",
    "S8S10ReachableStrictFFInduction",
    "S8S10SameSlotOverlapInduction",
    "LogDHeightCompressedGrammar",
    "UTLCInfoPerStepDichotomy",
    "TightSubLogAndTwoSidedDisjLB",
    "PlanarBoxWindingTopologicalK",
    "UTLCCompensatedBetaSharpBoundary",
    "S8S10SharedDAGSelfAmpBarrier",
    "OneHoleContextTopTreeEval",
    "TopTreeOlogDGrammarConcat",
    "UnifiedUTLCPolyRAMBridge",
    "PolarizedBoxParenthesisDepthLaw",
    "BetaStrippingDiamondDepthLaw",
    "LogLogDepthQuasiPolyToPolyRAM",
    "LiftHomomorphic2DSLPTransducer",
    "OnlineMatrixSLPConcatPotential",
    "Layered2DSLPOnlineEvalLB",
    "GoIContextSemanticsSiblingBound",
    "BetaFirstNoStrippingInduction",
    "LinearLogicBoxResonanceBound",
    "DirectWsemSubadditivePotential",
    "DyadicSubtreeEndoTransducer",
    "SymbolicBitEvalAltS1Collapse",
    "AltS1ScheduleAndW1Hardness",
    "GlobalUTLCComplexityTightGap",
    "PolarizedBKMulticategory",
    "BreakpointCocycleAlgebra",
    "LadderQuotientCocycle",
    "DynamicAlgebraThompsonEmbed",
    "StaticGoIExecutionInvariance",
    "HOVisibilityWellBracketingBK",
    "StaticRzzZeroAndRcaBound",
    "CausalCollisionSpanLCDA",
    "DyadicUltrametricJetSheaf",
    "JointRelativeAffinePairEval",
    "GrammarCompressedPQNormalForm",
    "AltS1RelativeJetEntropyBound",
    "CrossNodeJetModelLowerBounds",
    "UTLCReachabilityResourceAlgebra",
    "TropicalPiecewiseAffineDuality",
    "ThompsonFMetricGrowthGeometry",
    "FourInvariantExactImplications",
    "IntersectionTypeCopyRankBK",
    "StratifiedFixpointPhaseTransition",
    "ConfluentDualPotentialRAM",
    "GrandUnifiedBKMathTheory",
    "StCASRedTeamAndDichotomy",
    "UnconditionalRcmZeroAndStrahler",
    "StaticGoIDynamicWBVAndStrahler",
    "TracedMulticategoryStrahlerObstruction",
    "AltS1FiberBundleAnatomy",
    "GlobalCrossNodeJetEval",
    "LoopJetMacroRecurrence",
    "GlobalAndRelLoopModelHierarchy",
    "TropicalSubadditiveStrahlerAlgebra",
    "MultiTypeCopyRankToStrahler",
    "StabilizerProductAndAnnCosetGeometry",
    "FiveLayerOptimalCostDecomposition",
    "LasVegasCrossNodeCanonicalization",
    "FlatSlabGPUKernelCorrectness",
    "CompleteBenchmarkComplexityTaxonomy",
    "SuperlinearGlobalJetRedTeam",
    "DeterministicOnlineBaseSpaceConjectureA",
    "PaperA_CertifiedSpecBlueprint",
    "Sprint36DungeonEndgameMaster",
    "OpenS8S10PathLegalityAttack",
    "PolarizedLambdaBoxTopology",
    "BohmApproximantCopyRankStCAS",
    "StCASPieceAdversarialBreaker",
    "BreakpointSupportIntervalAlgebra",
    "BFLWCopyTaxAndLowerBoundDuality",
    "DyadPrefixOnlineBreaker",
    "DyadPrefixPotentialConjectureA",
    "OnlineContextSLPU4Height",
    "ActiveCoreRedTeamBreaker",
    "PureFPlusReferenceOracleBridge",
    "ThompsonFGroupGeometryBK",
    "MyhillNerodeDynamicBKEntropy",
    "Sprint37DualSummitMaster",
    "OrientedStCASProof",
    "LiftedNonIdCrossBoxProof",
    "ExpCopyTaxQuasiPolyProof",
    "Boss1SurgicalFalsifier",
    "OneRunLoopCancelBreaker",
    "PiecewiseTreeSubDAGSharing",
    "OnlineMatrixSLPBKEngine",
    "GeometricHalfConjectureAProof",
    "GlobalDAGReassocBreaker",
    "MeetInMiddlePairDualization",
    "AltS1ScheduleInvarianceAudit",
    "ProofNoCaseANonIdAb0Beta",
    "ProofLogSelfSharingQuasiPoly",
    "ProofCommutatorBirthAlignment",
    "GenBirthPotentialQuinticProof",
    "LogBoundedEvenFeedbackProof",
    "ProofNoCaseATwoSubcases",
    "AltS1PointEvalLowerBound",
    "AltS1ReassocLowerBound",
    "AltS1HigherExponentEscalation",
    "StrictSupportLaminarProof",
    "PortQuotientAlignmentProof",
    "Type1CrossLoopEliminationProof",
    "Type2DoubleBetaEliminationProof",
    "Boss1SurvivingRoutesFalsifier",
    "Boss1DirectStepInductionBridge",
    "SemanticPMaxGrowthHunter",
    "SemanticBreakpointSumPotential",
    "SemanticLadderPieceCountProof",
    "SemanticQuotientStCASProof",
    "BelkBrownSemanticWidthProof",
    "SemanticPLadBoss1Trichotomy",
    "SemanticGemsFalsifier",
    "OscillationBoundImpliesPolyRAM",
    "OscillationSumPotential25Rules",
    "SemStCASBoundednessProof",
    "HierarchicalSLPPieceCountProof",
    "UnifiedSemanticBoss1Master",
    "ConjShSqFFLaserFalsifier",
    "S8S10NoFFSelfSquaring",
    "ConjShPolarityObstruction",
    "SemanticDiamondDepthHierarchy",
    "PSlpCompositionLawProof",
    "ClosedUTLCProvenanceBridge",
    "OrderCutsAutomataEquiv",
    "BetaFreeHybridSoundness",
    "AffineRunCutAutomata",
    "ATGMultiCutAndCodeBK",
    "InterfaceSeparationAndFusion",
    "ConcreteProjectedS8S10Machine",
    "TwoEndedTurnsAndAlphabetReuse",
    "HalfOverlapReachabilityAnalysis",
    "SLPGrammarCutAutomata",
    "ATGW1SortingAndBregmanBK",
    "ReachablePromiseRankAndFrontProbe",
    "DAGExternalPopAndWRangeBound",
    "OperationalSqFFAndQuotientDepth",
    "LocalRankSoundnessAndGramCut",
    "ClosedUTLCATGToW1Bridge",
    "ReachableOddHoleAndActiveFront",
    "GermsOpNetSoundnessAndWExtBound",
    "CompressedQuotientAndFourRuleSqFF",
    "CanonicalQuotientGramCut",
    "LazyTreeMuxAndCopyTaxBarrier",
    "ReachableCliqueScalingAndOddHole",
    "UnifiedWExtAndGSolOpNetBridge",
    "OpNetDupPosNonFFAndSqFFClosure",
    "OnlineDynamicGramCutSynthesizer",
    "OnlineCellProbeChronogramAndLocalCausality",
    "ParametricTSwapKmAndGlobalOddHole",
    "OpNetSpillConservationAndWExtEndgame",
    "HierarchicalSegSLPAndLS10SqFFAudit",
    "CompressedRangeTableDAG",
    "Range2DAbsorptionAndNFWireAbBarrier",
    "ParametricUnboundedC5Separation",
    "SlpZ0CrucibleAndOpNetSqDWext",
    "SegSLPCompositionAndLS10UtUACrucible",
    "UnconditionalHeightAVLRangeTableDAG",
    "Interface1PSPACEVsInterface23HighRay",
    "NonSharedC5InvolutionAndInducedJoin",
    "BetaFreeContractionAndAntiDeferral",
    "SymmetricSegSLPCompositionAndSiege",
    "LeftSpineJumpNearLinearRangeTable",
    "Interface23ComplexitySandwichAndNonUFCrucible",
    "GlobalUnfilteredH7RankSeparation",
    "ZeroCommWextAndAntiDeferral",
    "OperationalDDMulSegSLPAndSiege",
    "Interface2DirOracleAndCompWPBridge",
    "CommDirComplexityAndPrecisionBarrier",
    "UnboundedGlobalUnfilteredRankSeparation",
    "FullZeroCommOperationalDetLinearRAM",
    "HierSegSLPAndDoubleLargeFFSiege",
    "TopSignCompressedLCPHighway3",
    "Below1SqueezeAndTopSignComplexity",
    "SecondFullTraceAndHigherUnfilteredSep",
    "UnconditionalZeroCommDetLinearRAM",
    "TwoTierStrahlerQuasiPolyAndSiege",
    "DetColeVishkinLCPAndNativeTopSign",
    "NativeBetaTopSignAndPNPrecision",
    "ExactRK4AndParametricUnfilteredSep",
    "DRAcyclicAndBoxPairingZeroComm",
    "SharedSegSLPDovAmortizedHighway2",
    "DualSemanticsPhantomQuotientAndDetLC",
    "DualSurvivingNBvsBFCrucible",
    "SideAAtlasAndOperationalAllM",
    "ZeroCommConverseAndSyncDRDupAnn",
    "CompClosedVsExplicitGrammarSeparation",
    "DynamicDetLCAndLohreyCompWP",
    "GeneralRightmostLeAndMultiCommDSep",
    "CplH7jK1ExactRankAndGap2Audit",
    "MultiOriginBoxSheetAndBetaConverse",
    "WextCrucibleAndMonotoneOrbits",
    "OperationalHighway3AndTopSignKernel",
    "LivePNSATCrucibleAndRightmostId",
    "CplH7jK1ExactRNFAClosure",
    "CplH7jK1N4E2SideBClosure",
    "FanDepthConverseAndTreeSheet",
    "PostCommStaircaseAndOrbitHierarchy",
    "RLEStackTopSignAndS4bHunt",
    "OperationalHalfBarrierAndH1Siege",
    "DblH7N4E1N4E2SideBClosure",
    "Cpl3WayExactRankClosure",
    "DirectedScopeConverseAndSemidirectTreeSheet",
    "PLIVTFixedGermAndOrbitTier4",
    "DetLCBitDyadicHighway3Upgrade",
    "FanIntervalDisjointAndH1Operational",
    "ZeroC38CoupledE1SideAClosure",
    "ZeroC38CoupledE2SideBClosure",
    "ScopeChannelClosureAndConfluentTreeSheet",
    "Boss1SingularityAndFusion",
    "FusedHighway13OpNet",
    "NonlinearBetaContextAndH1OpNet",
    "IterMycE1SideAClosure",
    "DblZeroCMixedSideBClosure",
    "BinderDominanceAndSelfSplitFGTreeSheet",
    "BFFirewallOpNetAndWFusedSiege",
    "ConcreteCVFusedHighway13OpNet",
    "SubIntvSlackCtxAndMultiCommH1OpNet",
    "DblZeroCE1E1SideAClosure",
    "DblZeroCK5E1K4E2SideBClosure",
    "HighTailBetaBridgeAndMultiStepGenSplit",
    "RecursiveDAGMissesAndSqOnUM",
    "ExecutableOnlineFusedSynthesizerOpNet",
    "RegimeBSubIntvAndParametricMultiCommH1",
    "AsymL6R4DormantE2SideAClosure",
    "AsymL4R6ActiveE2SideBClosure",
    "GlobalHighTailAndGenSplitDischarge",
    "Boss1WOnlineBFCascadingSiege",
    "LowDegreeNearLinearOnlineOpNet",
    "All9UnifiedSubIntvAndNestedMultiCommH1",
    "Atlas21SideAClosure",
    "Atlas22SideBClosure",
    "BetaVirtualHighTailAndOriginSplitDAG",
    "Boss1EffectiveSplitDepthAndLiftShielding",
    "SubQuarticAndBinarySearchOnlineOpNet",
    "ArbDepthNestedMultiCommH1AndChainedRegimeB",
    "Atlas23SideAClosure",
    "Atlas24SideBClosure",
    "ZeroC5K5CliffClosure",
    "InductiveExactVirtualAndCausalComm",
    "Boss1SamePieceDiamondAnd1QCross",
    "CubicAndTopDownLCPOnlineOpNet",
    "FullLowDl0AndInductiveNBH1Grammar",
    "Atlas25SideAClosure",
    "Atlas26SideBClosure",
    "UniversalKmCliffClosure",
    "CausalCostPruningAndSealedForest",
    "FreeGroupConjugationIndependence",
    "PostCommFrontierF2Faithful",
    "Strahler1QCallTreePolyWidth",
    "DyadicStrahlerConservation",
    "CoalesceFreeMissEquality",
    "PowCompressedDetLCHeight",
    "AmortizedTotalMissOnlineOpNet",
    "PowHeightVsAperiodicBoundary",
    "Atlas27SideAClosure",
    "Atlas28SideBClosure",
    "E5K4OvertakeClosure",
    "DynamicCellProbeOpNetBridge",
    "GlobalSubIntvReachDischarge",
    "UniversalPureFPlusRefBisim",
    "FrontierProjectionZeroCommPrefixSafe",
    "ReachableBFFSLPStructure",
    "GeneralSingleLCombinatorH1",
    "CascUTLCBFExpLowerBound",
    "MonotoneFSLPComplexityObstructionOrHardness",
    "Highway4SymbolicCombPoly",
    "HeavyPathJumpDetLCLogD",
    "PointEvalVsPieceTableCascUTLC",
    "OpNetFreeGroupKeyRefBridge",
    "NonFixesGeOneCopyTaxObstruction",
    "UnifiedJumpPowDetLC",
    "All9RuleSubIntvReachClosure",
    "Atlas29SideAClosure",
    "Atlas30SideBClosure",
    "NBvsBFPSPACEDichotomy",
    "GermsFreeEndRewiringSound",
    "ExecutableHighway4OpNet",
    "SafeEagerGaugeErasureConfluence",
    "Highway45MultiCombAutomaton",
    "Atlas31SideAClosure",
    "Atlas32SideBClosure",
    "Highway6BandSLPLiftTower",
    "OpenBoxLiftBandMonoid",
    "PieceSLPMultiNonterminalSolver",
    "PotentialBandWindowOracle",
    "GermsPotentialCompactWindowSynthesis",
    "Atlas33SideAClosure",
    "Atlas34SideBClosure",
    "Depth2BandPhaseTransition",
    "BFBridgeHighRayAnnihilationLaw",
    "Depth3SKIConstantWindowUniversality",
    "UniversalNBH1NetInvariant",
    "ExecutableHighway6JumpPowDeg2OpNet",
    "HybridH7BandOpNet",
    "Highway8MultiSlotCompactBandSLP",
    "Atlas35SideAClosure",
    "Atlas36SideBClosure",
    "OperationalNBPSPACEAndCausalScreen",
    "BinaryStackVsDyadicDuality",
    "OperationalRAMComplexityBridge",
    "Atlas37SideAClosure",
    "Atlas38SideBClosure",
    "UnconditionalOnlineTraceFaithfulClosure",
    "FullUTLCPrefixSafeDetectsClosure",
    "Depth3NBPSPACEAndSlot1Dichotomy",
    "UniversalWellBracketedDyckBridgeLaw",
    "FullBFLWOperationalTQBFCompiler",
    "Atlas39SideAClosure",
    "Atlas40SideBClosure",
    "Highway10SLPRopeSpineClause",
    "ClairvoyantPositiveSharingB1A",
    "RTA12LSCMicroStepAndBFShiftObstruction",
    "Atlas41SideAClosure",
    "Atlas42SideBClosure",
    "Boss2W1RAMLowerBoundAnalysis",
    "Atlas43SideAClosure",
    "Atlas44SideBClosure",
    "Highway10PlusSqrtUAndDelta1QReduction",
    "PotBandSafeAltDyckCombAndB1Q"
)
if ($includeBridge) {
    $modules += "RAMCostCertificate"
    $modules += "Candidate101UpstreamBridge"
}
if ($includeLampingBridge) {
    $modules += "UpstreamW2AndB3Advance"
    $modules += "UpstreamB3FullClosure"
    $modules += "UpstreamO2O3NonVacuous"
    $modules += "UpstreamO1O4Advance"
    $modules += "UpstreamPureFPlusOracleBridge"
    $modules += "UpstreamO2O3KeyedCommBeta"
    $modules += "UpstreamO1O4GeneralDuplicating"
    $modules += "UpstreamPolMixOracleBisim"
    $modules += "UpstreamO2O3StackIndexedBeta"
    $modules += "UpstreamO1O4NonIdCommClosure"
    $modules += "UpstreamO2O3UnbalancedStackBeta"
    $modules += "UpstreamO1O4GlobalCommConfluence"
    $modules += "UpstreamPolMixCompressedRAM"
    $modules += "UpstreamO2O3ArgSelfNestedBeta"
    $modules += "UpstreamO4GeneralExpansionBridge"
    $modules += "UpstreamPolMixUniversalBisim"
    $modules += "UpstreamO1O2O3UnifiedContract"
    $modules += "UpstreamO2O3GlobalInvariantBridge"
    $modules += "UpstreamO4GeneralDupExpansion"
    $modules += "UpstreamPolMixGeneralBisim"
    $modules += "UpstreamO2O3UniversalClosure"
    $modules += "UpstreamO4ArbitraryContextClosure"
    $modules += "UpstreamPolMixUniversalClosure"
    $modules += "UpstreamO2O3SharpObligationAttack"
    $modules += "UpstreamPolMixFullStepClosure"
    $modules += "UpstreamO1O4GrandSlamContract"
    $modules += "UpstreamAllAppPlacementBridge"
}

$leanVer = (& $LeanExe --version 2>&1 | Out-String).Trim()
Write-Host "Lean compiler: $leanVer"
if ($includeLampingBridge) {
    Write-Host "=== Compiling ALL 428/428 Lean 4 modules (399 standalone + 29 upstream bridges) ==="
} elseif ($includeBridge) {
    Write-Host "=== Compiling 401/428 Lean 4 modules (399 standalone + 2 S8S10 bridges; pass -UpstreamLampingLib for 428/428) ==="
} else {
    Write-Host "=== Compiling 399/428 standalone Lean 4 modules (pass -UpstreamS8S10Lib <path> for all 428/428) ==="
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
    $natDec = ([System.Text.RegularExpressions.Regex]::Matches($noLine, "\bnative_decide\b")).Count
    $admits = ([System.Text.RegularExpressions.Regex]::Matches($noLine, "\badmit\b")).Count
    $unsafes = ([System.Text.RegularExpressions.Regex]::Matches($noLine, "(?m)^\s*unsafe\s+")).Count
    $implBy = ([System.Text.RegularExpressions.Regex]::Matches($noLine, "implemented_by")).Count

    if ($axioms -gt 0 -or $sorries -gt 0 -or $natDec -gt 0 -or $admits -gt 0 -or $unsafes -gt 0 -or $implBy -gt 0) {
        throw "Audit failed on ${mod}: axioms=$axioms, sorry=$sorries, native_decide=$natDec, admit=$admits, unsafe=$unsafes, implemented_by=$implBy"
    }

    $sw = [System.Diagnostics.Stopwatch]::StartNew()
    $out = (& $LeanExe -j $Threads -o $olean $src 2>&1 | Out-String)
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
    Write-Host ("  [PASS] {0,-42} | {1,5} lines | {2,3} pub (+{3,3} priv) | {4,6}s" -f $mod, $lines, $pub, $priv, $sec)
}

Write-Host ""
Write-Host ("ALL {0}/{0} MODULES VERIFIED CLEAN: {1} lines, {2} public theorems ({3} total), 0 errors, 0 warnings, 0 sorry, 0 custom axioms, 0 native_decide ({4}s)." -f $modules.Count, $totalLines, $totalPub, ($totalPub + $totalPriv), [math]::Round($totalSec, 2))
