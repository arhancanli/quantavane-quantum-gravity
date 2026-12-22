> Internal check made inside the project with AI tools on 22 December 2026. It is not peer review or outside review.

# Referee report on Theorem A (QG1_LANE1.md, sections 1 and 2)   22 Dec 2026, 13:01 - 13:17

**Verdict: ACCEPT WITH FIXES.** Theorem A and its proof are correct for every t. The corollary's inequality and "at least FOUR"
are correct. The last sentence of the corollary ("Ju-Czech's (14) has exactly four, so four is sharp") is wrong for facets and
must be changed (fix 1). Fixes 2-6 are wording or missing one-line reasons; none changes the argument.
I read only sections 1 and 2 and the statement in STATE_QG1.md, and used no code from hec6/lane1.

## Fixes
**1. (Error.) Sharpness.** (14) is a valid inequality but NOT a facet. The corollary itself shows this: for the pair A,D, (14) takes
the value 2 on the Bell pair and only two positive regions (ACFG and AEGO) separate A from D, so (14) - I(A:D) >= 0 is valid and (14)
splits. Ju and Czech do not call it a facet; they extract a 42-term facet F1 from it. In their seven explicit facets the number
of distinct positive regions separating A from B is 9, 10, 10, 9, 9, 8, 9. None has four. Replace the sentence by:
> "Ju-Czech's (14) is a valid inequality with exactly four, and (14) - I(A:B) fails on their graph. So four is sharp for Theorem A and
> for valid inequalities. It is not known to be sharp for facets: (14) is not a facet, and their seven explicit facets have 8 to 10."

STATE_QG1.md needs the same change where it says "So a non-superbalanced facet has >= 4 of them; Ju-Czech's (14) has exactly 4".

**2. S'(AB) = S(AB) is never argued.** Add: "S'(AB) = S'(T) and T is one of the Y, so (2) covers it."

**3. "The old min cut of Y avoids K" needs its reason.** Add: "If W is a min cut of Y, then |d(W-K)| + |d(K-W)| <= |dW| + |dK|, and K-W
contains A, B and no other terminal, so |d(K-W)| >= |dK| and W-K is also a min cut. Its cost is unchanged by the normal form, so
S~(Y) = S(Y)."

**4. The formula for g~ needs its reason.** Add: "By submodularity (W+K contains A, B and no other terminal) the min cuts of A and of B in
G~ can be taken inside K, so S~(A) = w(A) + f({A}), S~(B) = w(B) + f(Q-B), S~(AB) = w(A) + w(B) + w(inner)."

**5. S' is used for two graphs.** Call G'' the graph with c' but without the last A-B edge. Then (1) gives S''(AZ) >= S~(AZ) - g~, (3) gives
S''(AX_i) <= S(AX_i) - g~, and the A-B edge of weight g~ - g >= 0 raises exactly the A|B-separating cuts, by g~ - g. State that G'' keeps
the boundary and outside edges of G~, and that fewer than three regions are handled by repeating one.

**6. Section 1, last line.** "What is needed is only (1)-(3)" should read "(1)-(3), with one label bit and one condition (3) per region, are
sufficient". Necessity is not shown.

## Line-by-line check (all hold)
- *Normal form.* A = 111 and B = 000 since every U_i contains A and not B. A rerouted edge is cut at least once by any cut separating its
  ends, and exactly once in direction i if the ends differ in bit i, so H_i with the old outside part still costs S(AX_i). g~ >= g follows.
- *(1).* Passing from (U,O) to (V,O) changes only boundary edges at V sym.diff. U, all inner, at cost <= w. Correct for all Z.
- *(2).* Pulling V out changes the cost by at most w(V) - c'(dV) <= 0. This covers every cut of Y, since A and B lie outside it.
- *Duality.* Farkas with c' >= 0 gives exactly the stated system. The g~ terms are -|y| from (1) and +|z| from (3), so D = |z| - |y| is
  the right sign. An A-B chain uses each direction once and meets every dU, so D >= 0. Measure: |y| + 2r = |z|.
- *(a).* Chain from B: |P(x)| - r + n(x) <= z(x). Chain from A: |z| - |P(x)| - r + n(x) <= |z| - z(x). Hence |d_x| <= r_x (so r_x >= 0).
- *(b).* |P(x) sym.diff. P(x')| + |n(x)-n(x')| <= z_i, and |P(x')|-|P(x)| = d_x' - d_x + z_i. Together these give (b).
- *Halving.* Each of the two terms at x is <= (d_x + r_x)/4, using -d_x' <= r - n(x') and n(x') + |n(x)-n(x')| >= n(x); same at x'. A point of
  P(x)-P(x') is either removed from x or added to x', and level-2 sets only grow, so nesting holds for all six pairs at once,
  even when the halves for different pairs overlap.
- *Size repair.* Step 1 only shrinks level 1 and grows level 2. Step 2 keeps the union of the two sets below, of size
  <= z_i + z_j = z(x'). Step 3 stays inside two sets already of exact size, whose intersection has size >= z_i. Each set is
  corrected in at most one step and never touched again, so no step undoes another, and nesting survives each step.
- *Total change.* Level 1: d_x if step 1 acts, else R + (R - d_x) = 2R - d_x <= r_x. Level 2: -d_x', or A' + (A' + d_x') <= r_x'.
- *Integration.* The sum of c over edges gives sum z_i c(dH_i); the w term is <= sum_x w(x)(r - n(x)). This contradicts the strict
  Farkas inequality.
- *Degenerate cases.* X_i empty or = T, equal or nested X_i (unused labels, zero weights), g = 0 (G' = G works), |z| = 0 (forces y = 0 and
  y0 = 0): all fine. K may be any min cut; "smallest" is not used.
- *Section 1.* The bounds 0 <= f <= w, the two-star routing and the "<=" correction are right.
- *Corollary.* Count regions as bipartitions after collecting like terms (each named by its side without B). Negative separated terms use
  S(AZ) <= S'(AZ) + g, non-separating terms are equal, e(S') >= 0 because G' is a graph. For the facet statement: the cone is
  full-dimensional, so a facet that is a sum of two valid inequalities is proportional to both, hence to I(A:B). If A or B is the purifier,
  "subadditivity" means its purified form (Araki-Lieb).

## Programs (own code, hec6/referee_thma/, one process, nice 10)
Run with python3 -I.
1. `graph_test.py`, from the statement only: a cutting-plane LP looks for G' over all pairs of terminals, vertices outside K and one vertex
   per label. Any G' found is re-checked in exact integers, by enumerating all cuts. "exact" means every condition held.
   - `random 40 1` and `random 160 11`: 14,845 random graphs with g > 0 (t = 3-5; equal, empty and full X_i included), all exact.
     Most are easy: only 1,158 use two or more inner labels of K.
   - `struct 160 11`: 881 with g > 0, all exact. These are the Ju-Czech graph with weights changed to 0-3 or two parties merged, and three
     of its four regions or three random ones; 577 use two or more inner labels.
   - It also asserts the normal-form claims (S~ >= S, the equalities, g~ >= g, a min cut of Y avoiding K). No failure.
2. **Required control** (`control 0 1`): on G7 each of the 4 triples from ACDE, AEGO, ADFO, ACFG is solvable (exact), and all four together
   are INFEASIBLE (slack 0.195 > 0), as required. The LP proves this only on its own vertex set (floating point). For every G': (14)
   is 0 on G7 and 2 on the Bell pair, so such a G' would have (14) <= -2, but (14) is valid (`contraction14.py`: 120 pairs, 0 violations,
   all 8 boundary conditions).
3. `cube_test.py`: the repair algorithm on 435,797 random dual solutions with random choices, every claimed bound asserted, no failure.
   See-saw LP search for a violation of the final inequality: 7,353 runs, max 1e-16. Control with g~ scaled by 1.05: violated in all 6,042
   runs (a weak control; it only shows the search can report a violation).
4. `corollary_test.py`: for the 14 pairs where (14) has a positive Bell value and at most three separating regions,
   (14) - (value/2) I >= 0 held on all 2,965 graphs. Control: pair AB (four regions) fails, as it must.

Not checked: the author's own count of 3,568 instances (not needed for the proof), and sections 3-6.
That the seven Ju-Czech inequalities are facets is their claim; I only counted regions.
Note: `cube.log` prints wrong counts for F1 (its parser does not expand the factored form); the right line, 42 terms and 9 regions, is in
`corollary.log`.
