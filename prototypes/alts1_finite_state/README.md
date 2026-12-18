# Finite-state bookkeeping for AltS1

[中文证明与算法](Main/README.md) · [Executable rules](Main/bits.py) · [Exact-key lower bound](Main/Visits.md)

This standalone research prototype specializes the allAPP, root-nfrc, full-wire rules to AltB68B0101_S1(m) for m ≥ 2. Each of its m blocks may also be chosen independently from B68 and B0101. No existing engine or theorem is changed.

For every legal schedule, the proposed online rule uses at most four states per cell type to decide both fan equality and the β slot-zero bit. Initial fan colors distinguish the two fans inside F and the second trailing C₂ fan from the rest. At actual encounters equal colors mean ANN. A local state transition on copying also resolves the β tests that depend on the history of BASE2. The implementation never evaluates a point during reduction. It optionally retains exact signed wire expressions with the β bits already resolved.

The bound is O(n + t) word operations for a prefix of t interactions, with array-indexed ports and a supplied schedule or a constant-time queue. Python uses dictionaries. This does not bound arbitrary point queries, the cache footprint of an existing engine, or bookkeeping on general UTLC terms. The separate exponential lower bound in [Visits.md](Main/Visits.md) assumes full point evaluation by unit generators with only exact-input caching. It does not apply to jumps or interval summaries.

## Reproduction

From this directory with Python 3.12 and assertions enabled, run

```sh
python -B check.py --no-lean
python -B check.py
python -B check.py --scale
```

The default run also requires Lean 4.24.0 via elan. It compiles into a temporary directory and audits selected declarations. The scale option runs the specialized machine through m = 256 against closed-form counts. Small exact-rational replays separately check every fan and β decision for m = 2, 3, 4 under three schedulers.

The optional `python -B check.py --external` additionally runs [compare.py](Main/compare.py) against the historical ReAssoc39Net. Set BK_ROOT to the research tree containing `sprint_39/01_global_dag_reassoc_alts1/test_reassoc39.py` and its dependencies. That separate tree is not bundled here. The recorded [88 differential runs](Main/comparison.txt) cover 164,928 interactions, including 63,564 β tests. The [larger runs](Main/scale.txt) check counts only.

## Review map

1. [Prefix](AltShape/README.md) proves closure under weighted η-chain composition and explains the actual shared S binder. [template.py](Main/template.py) checks the decorations on the normalized S copies.
2. [Beta bits](AltDecision/Beta.md) derives the dyadic exponent inequalities. [Main §4](Main/README.md) explains how local marks identify the relevant events.
3. [Residual net](AltBatch/README.md) uses eight symbolic open-net modules. The reducer routes by color and the independent layer labels must agree at every comparison.
4. [Transfer.lean](Main/Transfer.lean) proves the abstract labeled diamond argument. The other Lean files cover the chain algebra, address separation and the arithmetic cores of both bounds.

The overall argument combines paper proofs, executable finite checks and Lean lemmas. It has no end-to-end formalization of the compiler, concrete wire model, graph rules or word-RAM cost. In particular, extending the colors to arbitrary closed terms would require a separate reachability argument.
