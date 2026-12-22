# Dilworth corollary of Theorem D, and Theorem L, in Lean 4 (Lean files lean/QGDil.lean, QGLFun.lean, QGLGraph.lean, QGLThm.lean; QGLocal.lean belongs to Theorem A)

STATUS (22 Dec 2026, 15:34): both are PROVED in Lean, no sorry, no native_decide, standard three axioms (section 5). Theorem L is proved WITHOUT the
locking theorem. Open: a fresh reader's check of sections 1 and 2, and the kernel replay.
This replaces the sentence "the Dilworth corollary is NOT in Lean" of LEAN_THMD.md (status and section 5), which I left as it was.
Definitions (`Network`, `S`, `I`, `val`, `Valid`, `bell`, `Extreme`) are those of Theorem A, unchanged (LEAN_THMA.md section 1).

## 1. Step 1: Dilworth for width two and "three pairwise incomparable negatives" (QGDil)
- `QGD.width_two`: a finite set s in any partial order with no three pairwise incomparable members is C u D with C, D chains (`IsChain (· ≤ ·)`). For regions, ≤ is
  inclusion. Not in Mathlib; proved here by induction (Galvin): remove a maximal a, split the rest into chains C, D, let x, y be the largest members of C, D that are
  incomparable to something in the other chain. x and y are incomparable, so x ≤ a or y ≤ a; say x ≤ a. Then {a} u {u in C : u ≤ x} and the rest are chains.
- `QGD.three_incomparable_negatives` (paper: Corollary in QG1_LANE4.md section 3): e `Extreme`, e X = 0 when B is in X, val e (bell A B) > 0, every negative region
  contains A. Then e is a positive multiple of I(A:B), or there are X, Y, Z with negative coefficients, no two of them comparable. As in `at_least_four`, "facet of the
  entropy cone = extreme valid inequality" is standard cone duality and is not formalised.
- `QGD.extreme_multiple`: the part of `at_least_four` that does not depend on the counting, for reuse: extreme, positive on the Bell pair, and e - (e(b_AB)/2) I valid
  imply a positive multiple of I(A:B).

## 2. Step 2: what the Lean Theorem L says, next to PRIOR_ART.md, Tool 1
```
theorem QGL.theoremL (e : Finset P → ℝ) (he : Valid e) (A B : P) (hAB : A ≠ B)
    (hB : ∀ X, B ∈ X → e X = 0) (F : Set (Finset P)) (hF : IsChain (· ⊆ ·) F)
    (hneg : ∀ X, A ∈ X → e X < 0 → ∃ Z ∈ F, X = insert A Z) (N : Network P) :
    0 ≤ val e N - val e (bell A B) / 2 * N.I A B
```
| paper | Lean | remark |
|---|---|---|
| e valid, written without B | `he`, `hB` | |
| the negative regions separating A from B are AZ_j, Z_j a chain | `hneg`, `hF` | without B, "separating" means "contains A"; F may be empty |
| positive regions and non-separating negative regions arbitrary | no hypothesis on them | this is the difference from Theorems C and D |
| conclusion | same | |
- `theoremL_graph`: N' with S'(AX_i) <= S(AX_i) - g for all i, S'(AZ) >= S(AZ) - g for all Z in the chain, S'(Y) = S(Y) for ALL Y without A, B, S'(AB) = S(AB).
- `two_incomparable_negatives`: an extreme e, positive on the Bell pair, is a positive multiple of I(A:B) or has two incomparable negative regions containing A.
- Check that the statement has content, `monogamy`: Theorem L applied to strong subadditivity S(02)+S(03)-S(2)-S(3) >= 0 (validity proved, value 2 on the Bell pair 01) gives
  S(01)+S(02)+S(12) >= S(0)+S(1)+S(2)+S(012) for every graph with four parties: monogamy of mutual information.

## 3. Proof of Theorem L in Lean (the coordinator's sketch, which goes through)
Rows of the Farkas system: pairs (Z, cut of the new graph for AZ), Z in the chain; sets V of labels without A, B, with bound W(V) (as (2) in Theorem A); the regions AX_i.
1. The chain gives ONE function P on the labels (`QGD.chain_frac`, unchanged), the sets V give n = weighted sum of their indicators, n = 0 at A and B.
   (H) for all rows: |P(x)-P(y)| + |n(x)-n(y)| <= z-distance.
2. `hull`: (K) P(x) + n(y) <= z(x u y) for all x, y, by (H) for (x,y), (x,0), (y,0). It needs only n(0) = 0, n need not be increasing. So the least f >= P with f and
   z - f increasing satisfies f + n <= z. The mirror image P(x) -> b - P(complement), n(x) -> n(complement) gives the lower hull g with (b - g) + n <= z(complement).
3. `three_functions`: psi = (f+g)/2, t = z - psi, e = |psi - P| + n. Then e <= t and t + e <= beta, and Step 4 of 2C gives increasing p, q with p + q = t,
   end values beta/2 and p - q >= |psi - P| + n.
4. `dualL`: as `dualC`; the extra n pays for sum over V of m_V W(V) exactly.
5. Graph step: S'(Y) >= S(Y) by pulling K out of a cut of Y in the new graph, cost at most W(trace). S'(Y) <= S(Y) as in Theorems A, C, D.

## 4. Tests before proving, and the exact point where two chains break (hec6/thmC_lean/)
- thmL_steps.py, exact fractions, 1,600 random data sets on cubes of dimension 2 to 4 (1,072 with n > 0, 1,054 with a reverse pair): (K), room for n on both sides, e <= t,
  t + e <= beta, (G), end values, total variation: 0 violations.
- The same program with TWO chains also found 0 violations in 1,600, although a failure is known. So a random search of this kind does not see it: no evidence for two chains.
- thmL_control.py, the known data (QG1_LANE2.md, "Where it stops" (a)): (H) holds, two chains break exactly at "room": z - f_1 - f_2 - n = -1 at the label 23. The reason
  is that (K) would need p_1(x) + p_2(y) + n(w) <= z(x u y u w), which is false there (4 > 3). With one of the two chains removed the room is there.
- That is a failure of this repair (the hulls taken one after the other), not of the conclusion: 2C notes that a repair of another form exists for this data.

Where "five" enters: nowhere. All statements hold for every number of parties and none decides CLAIM(5).

## 5. Compile record
`cd $QG_ROOT/lean && ./check.sh && ./full_thmC.sh && ./full_thmD.sh && ./full_thmL.sh` (the first three only if build/ is empty; full_thmL.sh waits
its turn while another Lean process on a QG file runs). Log with sha256: lean/full_thmL_20261222.log. 0 errors, 0 sorry, no native_decide, no added axiom, no option raised
in the four files. The earlier files are unchanged (same sha256 as in lean/full_thmD_20261222.log); their compiled versions were reused.
```
'QGD.width_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'QGD.three_incomparable_negatives' depends on axioms: [propext, Classical.choice, Quot.sound]
'QGL.theoremL_graph' depends on axioms: [propext, Classical.choice, Quot.sound]
'QGL.theoremL' depends on axioms: [propext, Classical.choice, Quot.sound]
'QGL.two_incomparable_negatives' depends on axioms: [propext, Classical.choice, Quot.sound]
'QGL.monogamy' depends on axioms: [propext, Classical.choice, Quot.sound]
```
Kernel replay: NOT done here (not on this Mac). Command: `leanchecker QGDil QGLFun QGLGraph QGLThm` with the LEAN_PATH of check.sh.

## 6. Not formalised (say so when quoting)
- "Facet of the entropy cone = extreme valid inequality"; a rational new graph; the locking theorem itself (it is not used).
- Two chains together with negative regions without A: open, see section 4.
- No fresh referee has yet compared sections 1 and 2 with the paper statements.
