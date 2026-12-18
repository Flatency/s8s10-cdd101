# Directed fan keys on interleaved copying fronts

For the historical allAPP compiler with a root nfrc, [PR 7](https://github.com/Flatency/s8s10-cdd101/pull/7) gives ANN ⇒ equal group keys. This follow-up gives a paper proof of the converse for the free group. It concerns all finite prefixes on closed UTLC inputs, including prefixes of divergent runs. Keys are updated using the actual directions of earlier COMM events.

* [General separation](Interleave/Proof.md). At every COMM the two pairs of slot elements freely generate a rank-four subgroup. To remove a copying front, replay interior steps twice, exterior steps once and boundary steps zero times. The induction measure is the size of the causal tree of a target wire, which need not equal the number of interactions. [Syntax audit](Overlap/Syntax.md) details pruning and closure under weighted substitution.
* [Reflections and order](Interleave/Order.md). One involution per initial fan suffices. A high label H sends a low label L to L and HLH. Edges from H to both outputs form an acyclic relation within a run. A fixed global ordering across programs is not implied. [An example](Strands/README.md) rules out using only affine reflections, and the same note examines the bit cost of a faithful matrix representation.
* [Complexity and experiments](Interleave/Cost.md). Given earlier directions, the compressed free-group word problem gives polynomial time for equality. Recovering directions without this information remains a separate cost. [Hybrid](Interleave/hybrid.py) combines sufficient tests with geometric comparisons and an exact tree-pair fallback. No general polynomial bound for this fallback or near-linear bound for the whole algorithm is claimed.
* [Quantitative bound and delayed directions](Poly/Bounds.md). Write S for initial size plus interactions plus two, and c for the number of COMM events. With directions available after each COMM, persistent dynamic strings give deterministic online equality in soft-O(S + c³) on a logarithmic-word RAM. The separate partial prototype can skip some directions and transfer proved ANN equations between charts. It stops if the rule itself is undecided.

## Checks

Run from this directory with CPython 3.12, assertions enabled. No checkout of another PR is required. The code reuses the [existing wiring kernel](../alts1_finite_state/Main/colors.py). The exact evaluator and tree-pair code are included locally so that the tests work on main. The second command adds the 5,000-term batch and uses elan with Lean 4.24.0.

~~~powershell
python -B check_fronts.py
python -B check_fronts.py --lean --long
python -B Poly/lazy.py --long
~~~

The proof notes are in Chinese. [Projection.lean](Interleave/Projection.lean) checks abstract cost, rebasing and directed-path lemmas. [Virtual replay](Interleave/virtual.py) and [pruning](Interleave/prune.py) exercise these operations on actual weighted graphs. The port correspondence, group argument and general induction are not formalized in Lean.
