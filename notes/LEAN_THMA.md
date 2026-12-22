# Theorem A in Lean 4 (lane file; subfolder lean/)

STATUS (22 Dec 2026, 14:49): Theorem A, the corollary and "at least four" are PROVED in Lean, no sorry, standard three axioms (section 4).
Open: a fresh reader's check of section 1, and the kernel replay. What is not formalised is in section 5.

## 1. What the Lean theorem says, next to the paper statement (QG1_LANE1.md section 2)

| paper | Lean (lean/QGDefs.lean unless said otherwise) | remark |
|---|---|---|
| finite graph with weights >= 0 | `Network P`: finite vertex type `V`, `w : V -> V -> R`, `w_symm`, `w_nonneg` | w u v = 0 means no edge. Parallel edges are one edge with the summed weight. Loops are allowed and never cut. |
| terminals | `term : P -> V`, injective | `P` is the finite type of ALL parties, purifier included. A and B are two elements of `P`; the paper's T is `P` without A, B. |
| cut, cost of a cut | `cut w U` = sum of w u v over u in U, v not in U | each edge is counted once, from its end inside U |
| cut for region X | `IsCut X U`: for every party p, term p in U iff p in X | other vertices are free |
| S(X), min cut | `S X` = minimum (`Finset.inf'`) of `cut w` over all cuts for X | `inf'` needs a proof that the set is nonempty, so there is no junk value; `S_le`, `exists_S` say it is an attained minimum |
| I(A:B) = 2g | `I A B = S {A} + S {B} - S {A, B}`; g is written `N.I A B / 2` | |
| X_1, X_2, X_3 subsets of T | `X : Fin 3 -> Finset P` with `A` not in `X i`, `B` not in `X i` | repeated or empty regions allowed, so "at most three" is covered |
| S'(AX_i) <= S(AX_i) - g | `N'.S (insert A (X i)) <= N.S (insert A (X i)) - N.I A B / 2` | |
| S'(AZ) >= S(AZ) - g, all Z in T | same with `>=`, for all `Z` without A, B | |
| S'(Y) = S(Y), all Y in T | `N'.S Y = N.S Y` for all `Y` without A, B | |
| S'(AB) = S(AB) | `N'.S {A, B} = N.S {A, B}` | |
| there is a graph G' | `exists N' : Network P`, same parties, its own vertex set | |

Real weights, because the entropy cone is a real cone and this covers every rational graph. Not formalised: that G' can be taken
rational when G is (true, since (1)-(3) is then a rational linear system).

Corollary (lean/QGThmA.lean). `val e N` = sum over X of e X * S X. `Valid e`: val e N >= 0 for every graph. "Written without B":
`e X = 0` when B is in X. e(b_AB) is `val e (bell A B)`, with `bell A B` an actual one-edge graph; `bell_S` proves that its entropy
is 1 exactly on the regions separating A from B. `corollaryA`: at most three X with A in X and e X > 0 implies
val e N - val e (bell A B) / 2 * I(A:B) >= 0 for every graph N.
`at_least_four`: if e is an extreme valid inequality (not a sum of two valid ones except multiples of itself), positive on the Bell pair,
then e is a positive multiple of I(A:B) or has at least four positive regions containing A. "Extreme valid inequality = facet of the entropy
cone" is standard cone duality and is NOT formalised; neither is the sharpness remark about (14).

Sanity checks in lean/QGThmA.lean, which would fail for a vacuous definition: the star with three unit edges has S = 1 on single parties and
I(0:1) = 1, so g = 1/2 (`star_S_single`, `star_I`); Theorem A applied to it gives a graph with S'(0) = 1/2, S'(2) = 1, S'(01) = 1; on the Bell pair the conclusion is
false for any number larger than g.

## 2. Proof in Lean: what is the same and what was made easier
- lean/QGFarkas.lean. Mathlib has no Farkas lemma for finite systems (only separation from closed cones and `PointedCone.DualFG`), so it is proved
  here by Fourier-Motzkin elimination.
- lean/QGCube.lean, `sizes` and `repair`. The non-atomic measure space is replaced by finitely many weighted atoms and "fractional sets", functions from
  atoms to [0,1]. Inclusion becomes <=, union max, intersection min, size the weighted sum. The halving is explicit:
  p -> (p + min(p, q, q'))/2 at level 1 and q -> (q + max(q, p, p'))/2 at level 2. Steps 1-3 of the paper are unchanged.
- lean/QGCube.lean, `threshold`. The price of fractional sets: f(U) <= cost of a fractional cut (co-area formula, one integral over [0,1]).
- lean/QGLocal.lean, `dual_ineq` (the inequality opposite to a Farkas certificate) and `cube_lemma` ((1)-(3) solvable).
- lean/QGGraph.lean, `theoremA`. Two simplifications of the paper proof:
  (i) edges inside K are NOT laid along cube paths; labels are merged and long edges kept. The bound needed, measure of the difference
      <= sum of z_i over the directions in which two labels differ, is `cube_dist`.
  (ii) g~ and the last A-B edge are not needed. Only 2g <= f({A}) + f(Q-B) - w(inner) is used, and since D >= 0 the dual inequality for g follows.
- New graph: vertices V + Q; old vertices of K stay as isolated points, so no subtype is needed.

## 3. How to re-run
`cd $QG_ROOT/lean && ./check.sh` (Lean 4.35.0, the existing Mathlib build in $MATHLIB_DIR, one
process, -j2). Files in order: QGDefs, QGFarkas, QGCube, QGLocal, QGGraph, QGThmA. The last one prints the axioms.

## 4. Compile record
22 Dec 2026, 14:40: all six files compile (Lean 4.35.0, Mathlib 56a0058), 0 errors, 0 sorry, no native_decide, no added axiom, no option raised.
Output of `#print axioms` for each of `QG.theoremA`, `QG.corollaryA`, `QG.at_least_four`, `QG.star_I`:
`[propext, Classical.choice, Quot.sound]`.
Rebuilt from nothing 14:40-14:48 by lean/full.sh, same result, with the sha256 of every source file: lean/full_20261222.log.
Kernel replay with `leanchecker`: NOT done. The one attempt grew to 11 GB and the governor killed it at 14:49:11 (exit 137 in the log);
that is no verdict on the proof. Do not start it on the Mac again; it belongs on a machine with 16 GB free (Kaggle CPU). Command:
`leanchecker QGDefs QGFarkas QGCube QGLocal QGGraph QGThmA` with the LEAN_PATH of check.sh.

## 5. Not formalised (say so when quoting)
- G' rational when G is rational.
- "Facet of the entropy cone = extreme valid inequality" (cone duality), used only to read `at_least_four` as a statement on facets.
- Sharpness: that four regions can fail (Ju-Czech's (14) and their graph).
- No fresh referee has yet compared section 1 with the paper statement. The kernel checks the proof, not the reading of the statement.
