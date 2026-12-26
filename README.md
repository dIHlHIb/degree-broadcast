# Telephone broadcasting with a minimum degree guarantee

**dIHlHIb** · [Paper](paper.pdf) · [TeX source](paper.tex) · [Lean statements](lean/Telephone/Main.lean) · [Review status](STATUS.md)

## Prior work

Harutyunyan, Harutyunyan and Khanlari posed the uniform minimum-degree bound as [Conjecture 3 on page 13 of their 22 August 2024 manuscript](https://www.lamsade.dauphine.fr/~aharutyunyan/Broadcasting_in_highly_connected_graphs3.pdf#page=13). We use its numbering and [telephone model, page 2](https://www.lamsade.dauphine.fr/~aharutyunyan/Broadcasting_in_highly_connected_graphs3.pdf#page=2). The [journal version](https://doi.org/10.1016/j.dam.2025.11.013) appeared in *Discrete Applied Mathematics* 382 (31 March 2026), 83–90. Its [Section 2 preview](https://www.sciencedirect.com/science/article/abs/pii/S0166218X25006493) explicitly assumes simple graphs throughout. An earlier proposal appears in [Khanlari’s 2023 thesis, Conjecture 5.2.1, printed page 68](https://spectrum.library.concordia.ca/id/eprint/992648/1/Khanlari_MCompSc_F2023.pdf#page=80).

The authors give bounds for vertex connectivity and for minimum degree at least half the order. [Ran Gu](https://doi.org/10.1016/j.disc.2026.115502) reports a bound of ⌈log₂ n⌉ plus a constant depending on a fixed positive minimum-degree fraction. That is the fixed-density assertion in Conjecture 1. We could compare only [Gu’s indexed abstract](https://pubs.eurekamag.com/research/111/996/111996435.php). The result below gives a specific formula down to minimum degree one.

## Result

Let G be a connected simple undirected graph on **n ≥ 2** vertices with minimum degree **δ**. From any specified source the algorithm constructs a broadcast in polynomial time using at most

**⌊3n/(δ + 1)⌋ + ⌈log₂ δ⌉ rounds.**

At time zero only the source knows the message. Each round consists of disjoint calls, each from an informed vertex to an uninformed neighbor. Receivers can call starting in the next round. The minimum duration from each source, maximized over all sources, is b(G). The construction therefore proves the inequality in Conjecture 3.

The proof starts local broadcasts from every third vertex of a longest shortest path from the source. Forwarding stays far enough ahead to avoid contention after redundant calls are removed. Batching the remaining receivers from the end of an ordered list gives a bound on how much time any block can still cost.

The lower-bound family is from [Erdős, Pach, Pollack and Tuza, p. 74](https://users.renyi.hu/~p_erdos/1989-28.pdf#page=2) and the conjecture paper. For powers of two δ ≥ 8 it comes within two rounds of the bound. No smaller universal coefficient than 3 works with the same logarithmic term, even with an additional constant. The contribution here is the constructive upper bound.

The upper bound and the necessity of the coefficient 3 are also proved in Lean 4, see below. The polynomial running time is proved on paper only.

## Reproduce

Use Python 3.10 or newer with the standard library. From this directory run

```sh
python3 -B check.py
```

This takes one to three minutes. The driver checks the example and a batch spanning an intervening block. It tests the scheduler on all 27,475 connected labeled graphs of orders 2 through 6 from all 164,030 choices of graph and source, plus 810 chain, clustered and random cases. It checks malformed inputs and witnesses as well.

[The independent checker](independent.py) audits calls as a tree with reception times. It shares no implementation with the scheduler or round simulator. Its exact solver enumerates the possible successor sets of each nonempty informed set by considering all matching choices. Strict supersets are solved first. It checks the mathematical bound for every source of the labeled graphs above, then for all 853 and 11,117 connected graphs of orders 7 and 8 up to isomorphism. It also checks 3,164,550 rounding cases. The command above runs it too. Run it alone with `python3 -B independent.py`. These finite checks support the review. The proof is independent of them.

## Use the scheduler

Input has integer fields `n` and `source` and an `edges` list of distinct undirected pairs on labels 0 through n−1. The [example](example.json) has 13 vertices and minimum degree 3. The [nine-round output](calls.json) satisfies the eleven-round bound. The paper gives a four-round optimum from 0.

```sh
python3 -B schedule.py < example.json > result.json
python3 -B check.py example.json < result.json
```

Output is a list of nonempty rounds of `[caller, receiver]` pairs. In witness mode the checker reads only the graph and schedule. It recomputes degrees and tests the deadline by integer powers of two. Simulation freezes the informed set at the beginning of each round.

## Lean

`lean/` contains a development for Lean 4.19.0 without further libraries. With `lean` on the path,

```sh
sh lean/build.sh
```

checks it in less than two minutes of processor time and prints the axioms used (only the three standard ones). Read the definitions in [Defs.lean](lean/Telephone/Defs.lean) and the statements in [Main.lean](lean/Telephone/Main.lean).

* `broadcast_bound`: a connected simple graph on n ≥ 2 vertices with minimum degree d has, from every originator, a legal schedule of at most ⌊3n/(d+1)⌋ + ⌈log₂ d⌉ rounds. `conjecture_three` says the same for b(G).
* `bound_nearly_attained`: for d = 2^e ≥ 8 and every u ≥ 2 some connected graph on n = u(d+1)+2 vertices with minimum degree d needs at least ⌊3n/(d+1)⌋ + ⌈log₂ d⌉ − 2 rounds from some originator.
* `coefficient_three_needed`: for each fraction p/q < 3, constant C and d = 2^e ≥ 8, some connected graph with minimum degree d needs more than ⌊(p/q)·n/(d+1)⌋ + ⌈log₂ d⌉ + C rounds from some originator.

The formal proof of the upper bound uses the decomposition and the forwarding of the paper with a shorter timing argument, described in Section 7 of the paper. It proves that a schedule exists. The running time, the Python programs and the 13-vertex example are not covered. [STATUS.md](STATUS.md) lists what is proved where.

## Limits and review

The algorithm uses full topology and a known source. It need not minimize broadcast time. We do not claim the exact extremal value, the half-density threshold of Conjecture 2, or priority over all other work.

The proofs, programs and text were produced with heavy use of AI systems. Independent AI reviews re-derived the proofs. The Lean files were written by an AI system and compared with the paper by another AI session. No human expert or journal has reviewed this work.

Code and example data are under MIT. Text is under CC BY 4.0. See [LICENSE](LICENSE).
