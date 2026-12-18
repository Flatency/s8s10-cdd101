# Fan comparison without the native β test

This directory studies closed UTLC terms compiled with allAPP, a root nfrc and retained wire weights. It uses the [existing wiring kernel](../alts1_finite_state/Main/colors.py) and a separate [exact point interpreter](BetaGeneral/general.py). A run may diverge. The assertions below concern finite prefixes with corresponding active pairs selected.

* [Low interval invariance](Germs/README.md). At each β use any increasing homeomorphism whose inverse on the upper ray is $y\mapsto 1+w^{-1}(y)$ for $y\ge1$. Every subsequent fan comparison keeps its three-way answer. In particular, always emitting the word [w]X removes the native β decision. The two splices may even use different admissible bridges. [A small example](Insulate/README.md) changes the two actual coordinates of an ANN.
* [Transport on the expanded port graph](FreeRack/README.md). For keys $(o,g)$, the lower copy in slot $i$ is $(p,g a_{o,i}g^{-1}h)$ if the high and low inputs are $(o,g),(p,h)$. Every true ANN has equal keys, for every group. The proof also forces a strict lower bound of 1 on the point arriving at an APP in PA.
* [The converse for complete copies](FreeRack/Blocks.md). After a full copy, the two families of conjugated slot generators remain freely independent. This includes some same-origin COMM events. The converse for arbitrary overlapping fronts is open.
* [Counterexamples](RackTest/Direction.md). No abelian group works universally. Even an ordered pair of complete free-group keys, with polarities, cannot recover COMM direction. [A 27-node term](RackTest/README.md) defeats bottom-up contraction by reverse left self-distributivity. [An exact recurrence on Ω](RackTest/Growth.md) gives exponentially long reduced words with eight live cells before each COMM.

The interaction trace here omits the native β bits. [PR 6](https://github.com/Flatency/s8s10-cdd101/pull/6) addresses the harder output contract that reports a designated bit. Its completed registers have an auxiliary loop fixing the upper ray. Section 3 of the invariance proof lets us erase such a loop in place. No near-linear bound for general PN or preservation theorem for arbitrary readout is claimed.

## Reproduction

Use Python 3.12 with assertions on. The default checks need only the standard library. Lean checks local algebra, gluing, arithmetic, and the last local-to-global step. The correspondence with port rewrites and the general theorems are paper proofs. Proof notes are in Chinese.

~~~powershell
python -B check.py
python -B check.py --lean
python -B check.py --lean --rust
~~~

The last command uses elan with Lean 4.24.0 and rustc (edition 2021), and audits small batches of both probes against exact rational arithmetic. See [survey](Insulate/README.md) and [matrix probe](RackTest/README.md) for the larger finite searches, including truncation rules. If the sibling directory from PR 6 is present, passing --pspace also checks its two one-variable fixed-gap terms. The comparison-only reducer in [skip.py](Germs/skip.py) never evaluates a β bit. It uses exact geometric PN queries and keeps a DAG of the changed weights.
