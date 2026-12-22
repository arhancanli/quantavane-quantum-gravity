# Theorem C in Lean 4 (lane file; Lean files lean/QGC*.lean)

STATUS (22 Dec 2026, 15:10): Theorem C is PROVED in Lean, no sorry, no native_decide, standard three axioms (section 4).
Open: a fresh reader's check of section 1, and the kernel replay. Section 5 says what is not formalised.

## 1. What the Lean theorem says, next to the paper statement (QG1_LANE2.md section 2C)
Definitions are those of Theorem A, unchanged (LEAN_THMA.md section 1): `Network P`, `S X`, `I A B`, `val e N`, `Valid e`, `bell A B`.

```
theorem QGC.theoremC (e : Finset P → ℝ) (he : Valid e) (A B : P) (hAB : A ≠ B)
    (hB : ∀ X, B ∈ X → e X = 0) (Z₁ Z₂ : Finset P)
    (hneg : ∀ X, e X < 0 → X = insert A Z₁ ∨ X = insert A Z₂) (N : Network P) :
    0 ≤ val e N - val e (bell A B) / 2 * N.I A B
```
| paper | Lean | remark |
|---|---|---|
| e >= 0 valid | `he : Valid e` | for every finite graph with real weights >= 0 |
| written without B | `hB` | same as in `corollaryA` |
| negative regions only AZ1, AZ2 | `hneg` | Z1 = Z2 allowed, so "one" and "none" are covered. Any number of positive regions, with or without A. The empty region (entropy 0) must have coefficient >= 0. |
| any finite set of parties | `P` any finite type | purifier included, as in Theorem A |
| e(b_AB) > 0 | NOT assumed | not needed, so the Lean theorem is slightly stronger. For e(b_AB) <= 0 it is trivial, since I(A:B) >= 0. |
| e - (e(b_AB)/2) I(A:B) valid | conclusion for every `N` | |

`theoremC_card` (lean/QGCCheck.lean): the same with "at most two regions have a negative coefficient, and all of them contain A", counted
as in `corollaryA`.
`theoremC_graph` (lean/QGCThm.lean): the graph statement behind it. For any finite nonempty family X_i and any Z1, Z2 there is a graph N'
with S'(AX_i) <= S(AX_i) - g for all i, S'(AZ_k) >= S(AZ_k) - g for k = 1, 2, S'(Y) <= S(Y) for all Y without A, B, and S'(AB) <= S(AB).

Checks that would fail for a vacuous statement (lean/QGCCheck.lean):
- `e₀_strong`: e = 2S(02)+S(03)+S(04)-S(023)-S(024), A = 0, B = 1, five parties. Two negative regions, both with A, value 2 on the Bell
  pair, validity proved. Theorem C gives e >= I(0:1), an equality on the Bell pair.
- `factor_sharp`: on the Bell pair the conclusion is false for any factor larger than e(b_AB)/2.
- The graph form on the star with three unit edges (g = 1/2): S(0) = 1 becomes exactly 1/2.

## 2. Proof in Lean: what is the same and what was made easier
Same: Farkas (QGFarkas, reused), Steps 1-4 with f, g, psi, L, p, q, the inequality (G), p used as a cut for B and q as a cut for A (the
coordinator's correction), beta g = (beta/2)(S(A)+S(B)-w(inner)). Different, all simplifications:
- NO UNCROSSING (QGCGraph, `frac_K`; QGCThm, step `F`). The Farkas rows are the cuts U' of the NEW graph for AZ_k themselves. With their
  multipliers y as weights, sum of y times indicator is one fractional cut of N; replace it inside K by psi_k. By the co-area formula
  (`coarea`) a fractional cut of mass b costs at least b S(AZ_k), and by the triangle inequality the change costs at most
  sum_x W(x) |psi_k(x) - p_k(x)|. No chain and no supermodular f_k are needed: only p_k(x) = sum of y over the cuts containing x.
- NO PATHS (QGCFun, `env`). "Max over y and over paths of p(y) minus decreases" is replaced by the least function f >= p with f and tau - f
  increasing. It exists because these conditions pass to infima, and each bound on f is read off from one competitor function.
- The key inequality for Step 1 is (K): p_1(x) + p_2(y) <= z(x u y) for ALL labels x, y (from (H) for the pairs (x,y), (x,0), (y,0)).
  This is the place where "two" is used. For three functions it is false: section 2C (b), 4 > 3 at label 123.
- The m-cube is `Finset ι` (A = everything, B = empty). New weights are allowed on ALL pairs of labels, not only on cube edges, so no cube
  edges, dimensions or directions appear; (H) for all pairs is what is used. The total variation bound is one line, `mono_abs` plus sum = z.
Files in order: QGCFun (functions), QGCGraph (fractional cuts), QGCLocal (`dualC`, the inequality opposite to a Farkas certificate), QGCThm, QGCCheck.

Test before proving: hec6/thmC_lean/steps.py, exact fractions, 750 random data sets on cubes of dimension 1 to 4, rows NOT made into chains, 434
with a reverse pair: (H), (K), Step 1 (and least function = the paper's formula for f_1), e <= t, t + e <= beta, (G), total variation: 0 violations.

Where "five" enters: nowhere. Theorem C holds for every number of parties, as Theorem A does, and does not decide CLAIM(5). It does not conflict with
CLAIM(6) being false: it says nothing about three or more negative regions, or about a negative region without A.

## 3. How to re-run
`cd $QG_ROOT/lean && ./check.sh && ./full_thmC.sh` (check.sh builds the Theorem A files, needed once; full_thmC.sh
the five QGC files, about 80 s). Lean 4.35.0, the Mathlib build of LEAN_THMA.md, one process, -j2.

## 4. Compile record
Log with the sha256 of every source file: lean/full_thmC_20261222.log (RESULT done 22 Dec 15:10). The Theorem A sources have the same sha256 as in
lean/full_20261222.log; their compiled files were reused, not rebuilt. 0 errors, 0 sorry, no native_decide, no added axiom, no option raised in the QGC files.
```
'QGC.theoremC_graph' depends on axioms: [propext, Classical.choice, Quot.sound]
'QGC.theoremC' depends on axioms: [propext, Classical.choice, Quot.sound]
'QGC.theoremC_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'QGC.factor_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'QGC.e₀_strong' depends on axioms: [propext, Classical.choice, Quot.sound]
```
Kernel replay with `leanchecker`: NOT done (forbidden on this Mac; Kaggle CPU with 16 GB). Command: `leanchecker QGCFun QGCGraph QGCLocal QGCThm QGCCheck`
with the LEAN_PATH of check.sh.

## 5. Not formalised (say so when quoting)
- The new graph rational when the old one is (as for Theorem A).
- The remarks of section 2C under "Where it stops" (non-separated negatives, three negatives): numerical or by example, not in Lean.
- No fresh referee has yet compared section 1 with the paper statement. The kernel checks the proof, not the reading of the statement.
