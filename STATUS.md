# Review status

**Research manuscript, 26 December 2026. Reviewed by AI systems only. No human expert or journal has reviewed it.**

Proofs, programs and text were produced with heavy use of AI systems.

| Part | State |
|---|---|
| Paper | Three independent AI reviews re-derived the upper bound and the lower-bound family and found no gap in the proofs. |
| `lean/` | Checked by Lean 4.19.0 with the standard axioms `propext`, `Classical.choice`, `Quot.sound` only. Written by the AI system that did the second review. The third review, which wrote none of it, compared definitions and statements with the paper and the 2024 manuscript and rebuilt everything from a clean copy. |
| `check.py`, `independent.py` | Run successfully. They test particular schedules and all small graphs described in the [README](README.md), not the general theorem. |

## Proved in Lean

* From every originator of a connected simple graph on n ≥ 2 vertices with minimum degree δ there is a legal schedule of at most ⌊3n/(δ+1)⌋ + ⌈log₂ δ⌉ rounds, and b(G) is at most this number.
* For δ = 2^e ≥ 8 and u ≥ 2 some connected graph on n = u(δ+1)+2 vertices with minimum degree δ needs at least ⌊3n/(δ+1)⌋ + ⌈log₂ δ⌉ − 2 rounds from some originator.
* The coefficient 3 cannot be replaced by a smaller fraction, even with an additional constant.

The formal proof times the calls differently from Sections 3 to 5 of the paper. Section 7 of the paper describes the difference. The timing of Sections 3 to 5 itself has not been formalized.

## On paper only

* The polynomial running time of the construction.
* That the Python programs implement the construction, and the 13-vertex example of Section 6.
* All statements about earlier work.

## Earlier work

The comparison uses Conjecture 3 in the authors’ 2024 manuscript. The journal preview confirms the graph convention, but the wording and numbering in the journal version have not been checked. The comparison to Gu uses an indexed abstract only. We make no claim of exhaustive literature coverage.
