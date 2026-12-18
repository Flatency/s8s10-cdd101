# A designated β bit is PSPACE-complete

This prototype concerns a specific interface of the historical allAPP network with root nfrc and exact wire semantics. The input is a closed untyped λ-term, the index of an initial APP, and a unary interaction budget. The question is whether this APP performs a β with slot0 true within that budget under FIFO. A β reads the wire from the λ principal port to the APP principal port and returns true exactly when $w(1)\le 1$.

* [Construction and proof](OrderTheory/README.md) reduce prenex TQBF to one point comparison on a real reachable graph. The crucial step is a pair of constant-size λ gadgets realizing local inverses. Each circuit register reduces to one λ with a loop on its auxiliary ports before it is copied.
* [Space bound, schedules and a fixed gap](Hardness/Membership.md) give the converse and a strengthened reduction. All fan meetings in the construction are ANN. A variant has $w(1)$ equal to $7/8$ or $9/8$ and zero abelianization in both cases. It also works under any maximal native schedule.
* [Bridge.lean](Hardness/Bridge.lean) checks the core low-interval and high-ray identities over rationals. The end-to-end reduction, graph arguments and complexity bounds are paper proofs. [pl.py](Hardness/pl.py) checks the localized group identities and verifies the four generated residuals by exact piecewise-linear refinement.

A uniform polynomial-time algorithm that reports every native β bit would imply P = PSPACE. The constructed terms all normalize to I. The proof does not establish hardness for returning the normal form alone, for fan comparison alone, or for an implementation allowed to skip these bits.

The construction uses the commutator identity after Corollary 30 of [Bartholdi, Figelius, Lohrey and Weiß](https://arxiv.org/pdf/1909.13781#page=19). It supplies a fixed-point readout and a closed-term compilation step. Hardness for equality of whole group elements alone would not give the designated-event result.

## Reproduction

Run from this directory with CPython 3.12, assertions enabled. The default run uses the standard library and the existing [AltS1 kernel](../alts1_finite_state/Main/colors.py) for compilation and local wiring. No role-based decisions from that specialization are assumed.

~~~powershell
python -B check.py
python -B check.py --lean
python -B check.py --lean --external
~~~

The second command also requires elan with Lean 4.24.0. The last command additionally needs BK_ROOT pointing to the historical research tree containing sprint_39. The [schedule log](Hardness/schedules.txt) reports the quantifiers, matrix, schedule, variant, initial size, APP, event number, image, (interactions, ANN, COMM), and number of true β bits. These one-variable examples run against the exact Fraction evaluator and, with --external, Sprint 39A. The [construction log](OrderTheory/verify.txt) also includes two-variable examples using certified high-ray identities to avoid expanding very large intermediate points. The verifier is separate from the polynomial-time map constructing the term and the schedule.
