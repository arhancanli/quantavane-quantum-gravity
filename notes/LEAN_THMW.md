# Theorem W in Lean 4 (lane file; Lean files lean/QGW*.lean)

STATUS (22 Dec 2026, 15:30): Theorem W and the corollary on valid inequalities are PROVED in Lean: no sorry, no native_decide, no option raised,
only the standard three axioms (section 5). Open: a fresh reader's check of section 1, and the kernel replay (not run here, as briefed).

## 1. What the Lean theorem says, next to the paper statement (QG1_LANE3.md section 1, called Theorem B there; INTERNAL_CHECK_W.md)

`QGW.theoremW` (lean/QGWThm.lean). Networks, cuts, S and I(A:B) are those of LEAN_THMA.md section 1 (lean/QGDefs.lean, unchanged).

| paper | Lean | remark |
|---|---|---|
| G, terminals = all parties, purifier included | `N : Network P`, `A B : P`, `A ≠ B` | parallel edges are one edge with the summed weight, loops never count, weight 0 = no edge |
| K a min cut of AB, no other terminal in K | `N.IsCut {A,B} K` and `cut N.w K = N.S {A,B}` | ANY min cut, not only the smallest |
| I = G[K - {A,B}], positive edges, loops deleted, parallel edges merged | `inside N K A B : SimpleGraph {v // v ∈ K ∧ v ≠ term A ∧ v ≠ term B}`, adjacent iff `x ≠ y ∧ 0 < N.w x y` | a Mathlib simple graph on exactly those vertices |
| every component of I has at most as many edges as vertices | `AtMostOneLoop G`: for every `C : G.ConnectedComponent`, `Nat.card C.toSimpleGraph.edgeSet ≤ Nat.card C` | literally the count; all these types are finite, so `Nat.card` is the true number |
| G with some weights inside K lowered | `w'` symmetric, `0 ≤ w' ≤ N.w`, `w' u v = N.w u v` unless u and v are both in K; `N.reweight w'` is N with these weights | same vertices, same parties |
| S - g b_AB is realised, all regions | for every `X : Finset P`: `(N.reweight w').S X = N.S X - if (A ∈ X ↔ B ∈ X) then 0 else N.I A B / 2` | the condition says exactly "X separates A from B". Equality, not only <= |

The loop condition is the paper's own count, not a substitute. The proof uses an equivalent form, and the equivalence is proved too:
`atMostOneLoop_iff`: a finite graph satisfies the count iff there is a map p from vertices to vertices with p x = y or p y = x for every edge xy
(every edge is charged to one of its ends, different edges to different ends).

Corollary. `corollaryW` (= Corollary B2): e valid (as in corollaryA), e(b_AB) > 0, N with I(A:B) > 0 and e(S_N) = 0. Then for EVERY min cut K of {A,B} some
component of the inside of K has more edges than vertices. The number of regions in e does not enter, and e need not be written without B.
Also proved: `valid_of_loop` (with the loop condition, e(S_N) >= I(A:B)/2 * e(b_AB)) and `theoremW_bell` (a graph realises S - I(A:B)/2 * S_Bell).

Sanity checks in lean/QGWThm.lean: Theorem W applied to the star with three unit edges (K = {0,1,3}, g = 1/2) gives S'(0) = 1/2, S'(2) = S'(01) = 1; the
triangle satisfies the loop condition; two triangles with a common edge (4 vertices, 5 edges) do not.

## 2. The proof in Lean, and where it is simpler than the paper
- **Loops become pointers** (QGWGraph.lean). Tree rooted at one end of the extra edge, every vertex points towards the root. The condition is inherited by
  smaller K and smaller weights with the same p, so nothing has to be said about subgraphs or contractions.
- **No components, no contraction** (`labels`). An "exit" is a vertex whose pointer edge joins R to K - R; it gets a tight cut that blocks this edge. Every other vertex
  takes the cut of the vertex it points to. So two adjacent vertices on the same side of R have the same cut, which is all that Step 3 needs, and
  every edge of D is reversed by the cut of one of its ends, which is Step 4.
- **Inequality (\*)** (`inequality_star`, QGWStar.lean) in vertex form, for arbitrary tight cuts L v that agree on adjacent vertices of the same side:
  |dP| + |dQ| - |dK| <= 2 (c(D) - sum of rev). It is a sum over ordered pairs of vertices, and the two orders of each edge add up to <= 0. That is
  a table of 25 positions times 16 membership patterns (`table`). It needs no blocking and no loop condition, as in the paper.
- **Step 1** (`posimod`, `improve`): for w' and U without A, B: |dU| + |dK| >= |d(U-K)| + |d(K-U)|. K is replaced by a min cut inside K with the fewest vertices.
- **Step 2** (`walk_delta`): instead of a path, weights delta built along an allowed walk, with delta(dU) >= 1 for every cut around A without B and = 1
  for the tight ones. The walk need not be simple. `small` picks one step size for finitely many strict inequalities.
- **Largest extraction** (`adm_compact`, `theoremW`): the pairs (w', x) form a compact set; x is maximal; `improve` contradicts x < g.

## 3. Numerical tests made before the proofs (lean/QGW_test.py, exact integers and fractions)
`PY QGW_test.py 7 1500` from lean/: pair table 204 states, worst value 0. 1,500 random networks (3 to 5 parties, 1 to 4 inner vertices, g > 0, loop condition):
pointer map, B reachable, delta >= 1 on all cuts and = 1 on tight ones, strictness of the smallest min cut, and all regions after one step: 0 failures.
Control: 148 networks with two or more loops were met and none was stuck, so this run says nothing about sharpness.

## 4. How to re-run
`cd $QG_ROOT/lean && ./full_thmW.sh` rebuilds the six Theorem A files and the five QGW files from nothing in its own folder build_W
(2 minutes, one Lean process). On top of an existing build/: `./check.sh QGWGraph QGWStar QGWStep QGWImprove QGWThm`.

## 5. Compile record
22 Dec 2026, 15:28 to 15:30, Lean 4.35.0, log with the sha256 of all 11 source files: lean/full_thmW_20261222.log. 0 errors, 0 sorry.
`#print axioms` for `QGW.theoremW`, `QGW.corollaryW`, `QGW.valid_of_loop`, `QGW.theoremW_bell`, `QGW.inequality_star`, `QGW.atMostOneLoop_iff`:
`[propext, Classical.choice, Quot.sound]` for each.
Kernel replay (`leanchecker QGWGraph QGWStar QGWStep QGWImprove QGWThm` plus the Theorem A files): NOT done; for Kaggle, with 16 GB free.

## 6. Not formalised (say so when quoting)
- Corollary B1 (at least g - l*m can be extracted). `inequality_star` already covers the unassigned edges; missing: the count l and a version of `blocked` with it.
- Sharpness: that two loops can fail (the graph of Ju and Czech).
- Moves H0, H1, H2 and the star move (QG1_LANE3.md section 2).
- That w' can be taken rational when w is.
- Theorem W does not decide CLAIM(5) and does not use "five".
