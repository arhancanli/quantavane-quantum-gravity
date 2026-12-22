> Internal check made inside the project with AI tools on 22 December 2026. It is not peer review or outside review.

# Second referee report on `paper/main.tex` (22 December 2026, 16:21 to 16:32; md5 of the text read: 71cb6724...8553)

Read: `LANE_RULES.md`, `main.tex` whole, `INTERNAL_CHECK_PAPER_1.md`, `RESPONSE.md`, `PRIOR_ART_2.md`, `anc/README.txt`. Not read: lane notes, Lean proofs (only
the names were looked up), other referee reports. My programs and logs: `hec6/referee_paper2/` (`lock2.py`, `lock2_named.py`, `cert_own.py`; run from inside that
folder, seconds each). Labels as in `LANE_RULES.md`.

## Verdict: REVISION NEEDED, FOR CREDIT AND WORDING. NO MATHEMATICAL ERROR FOUND.

Everything new since the first report is correct: Lemma 4, Lemma 10, Parts 2 and 3 of the proof of Theorem 2, Corollary 11, Corollary 18, Theorem 4(i).
But **Theorem 2 in full, with arbitrary non-separating regions, is a corollary of the locking theorem.** The paper says that only two special cases are, and Remark 12 gives a
reason why the general case should not be. That reason does not hold (point 1). This changes the status of one of the three headline theorems and must be fixed before release.

---

## 1. Theorem 2 follows from the locking theorem (Remark 12, Section 1, Section 12)

Remark 12 locks {A}, {B}, AB and the AZ, and stops because AB, AZ_1, AZ_2 cross pairwise. AB does not have to be locked. A count of paths replaces it.

**Statement (stronger than Theorem 2).** Let I(A:B) = 2g and let F be a union of two chains. There is a G', equal to G with some weights inside a minimum AB-cut lowered, with
S'(AX) <= S(AX) - g for **all** X in T, S'(AZ) = S(AZ) - g for Z in F, and S'(Y) = S(Y) for all Y in T.

**Proof (PROVED, given the locking theorem for real weights; not refereed).** Let g > 0 and let K be the smallest minimum AB-cut.
1. {A}, {B} cross nothing, and among three sets AZ two are nested. So some multiflow f (simple paths) locks {A}, {B} and all AZ, Z in F.
2. Let phi be the value of all A-B paths, phi_out the value of those that leave K, and a, b the values of the paths from A and from B to T. Locking gives
   S(A) = phi + a and S(B) = phi + b. A path from A or B to T meets the boundary of K at least once, an A-B path that leaves K at least twice. So
   a + b + 2 phi_out <= S(AB), hence 2(phi - phi_out) >= S(A) + S(B) - S(AB) = 2g > 0. **Some A-B path of positive value stays inside K.**
3. Lower the weights along this path by d, with 0 < d <= its value, and d small. The remaining multiflow still sends S(AZ) - d across every AZ, so
   S'(AZ) >= S(AZ) - d. The path crosses every AX-cut, so S'(AX) <= S(AX) - d for every X. By Lemma 4, S'(Y) = S(Y) for all Y in T.
4. Repeat by compactness as in Part 3 (or as in the set-up of Theorem 3, with 0 <= c' <= c): include the empty set and T in F, so I'(A:B) = 2(g - xi) > 0 as long as xi < g.
   The set K stays a minimum AB-cut because its weight and S(AB) do not change, so the new smallest cut lies inside it. QED

**Check (NUMERICAL, floating-point linear programs).** I maximised the value xi of an A-B flow inside K that can be subtracted with S'(Y) >= S(Y) and S'(AZ) >= S(AZ) - xi.
| graphs | F | result |
|---|---|---|
| 360 random graphs, 3 to 5 parties in T | two random maximal chains | xi = g in 360 of 360 |
| G_0 of Section 9.2 | 60 random pairs of maximal chains; all 21 pairs of negatives of (14) | xi = g = 1 in all |
| controls: G_0 with all 7 negatives of (14); nine-party graph with all 4 sets Z_k | known failures | xi = 0, both found |
The control "all Z" on the random small graphs never failed, so those graphs alone would be weak evidence. The two named controls are the real ones.

**What to change.**
- Section 1: "A related statement (Corollary 11) is a short corollary" hides that Theorem 2 is one too. Say it at the bullet of Theorem 2.
- Remark 12: "In general it is not obtained by locking the negative regions" is true only in the sense "all negative regions". Replace the rest by the proof above. Also,
  Theorem 2 implies (ii) as well as (iii): removing one Bell part adds only {A}, {B} as negative regions, which cross nothing.
- Section 12: "Two cases of Corollary 7 are corollaries" becomes "Theorem 2 is a corollary of the locking theorem together with Lemma 4 and a compactness argument".
- State Theorem 2 in the stronger form. The present proof (Lemmas 8 to 10, Part 1) may stay as a proof that does not use the locking theorem, and should be described as that.
- "Why two chains" (Section 4) should say that two chains is exactly the condition for locking the sets AZ.
- Theorem 2 keeps its content as a statement about Bell pairs. Theorems 1 and 3 and Section 6 are not affected.

## 2. The new steps, rebuilt one by one

| item | verdict |
|---|---|
| Lemma 4 | Correct. delta(K-M) - delta(K) = c(M,K-M) - w(M) > 0 because K is the smallest cut. "Up or down" is right; weights must stay >= 0, which should be said |
| Lemma 10 | Correct. {p > s} meets P in exactly AZ_j for s in the interval of j. Two small points: allow r = 0 (one of the two chains may be empty in the proof of Theorem 2), and do not call the total B_1, which is later the total of the first chain |
| Theorem 2, Part 1 | Correct with the new Lemma 10: (C1) to (C5), signs and the contradiction with (C3) rebuilt. Also feasible in 360 of 360 random graphs, m = 3 (NUMERICAL) |
| Part 2 | Correct. The weight in G_d is the stated convex combination; the first bracket is a cut of G, the second is (C1). For M with no vertex of G in it, w(M) = 0, so (6) is trivial; otherwise Lemma 4 is strict and d can be chosen |
| Part 3 | Correct. Adding the empty set and T to F keeps two chains; both lists then fix S'(A), S'(B). Boundedness, closedness and d <= 1 (so xi + d(g - xi) <= g) are all used and all hold. R_xi is a set of vectors, so replacing G by another graph at each step does no harm |
| Corollary 7 | Correct. e(b) < 0 cannot occur for valid e; harmless |
| Corollary 11 | Correct. phi_pq >= i_pq/2 uses that the singletons are locked; e(b_pq) >= 0 is used in the right place. The example on the star with four legs is right (4 against 6) |
| Corollary 18 | Correct, all four clauses, including existence of the graph in (4). "Its negative regions that separate A from B do not form a chain" is implied by the sentence before |
| Theorem 4(i), nonincreasing h | Correct. r_i = -e(b_ci)/2, F <= 0 on all of [0,Y], and the first slope of the piecewise linear interpolant is <= 0. The author is right that e(b_ci) >= 0 needs no hypothesis. It is (1.6) of CFWX: weak majorization is the same as the inequality for all nonincreasing concave h |
| Section 2.2, full dimension; Remark 14 (contraction map) | Correct |

Two sentences around Theorem 4 are not right:
- **Section 10, introduction: "This also tells at which pairs a valid inequality that is not superbalanced passes the test."** It gives a sufficient condition only. S(co) + S(i) - S(cio) >= 0
  is valid, has e(b_ci) = e(b_oi) = 2, violates (39), and passes the test for (c,o), since no region cJ occurs in it. (Passing forces only
  e(b_co) = 0 and e(b_ci) = e(b_oi) for all i: take h = 1, -1, t, -t.) Write "This also gives pairs at which a valid inequality must pass."
- After (39): "It says nothing about other pairs" contradicts "For this pair the first half of (i) still applies" a few lines later.

## 3. The answers in RESPONSE.md

| point | adequate? |
|---|---|
| E1 | Yes, all three places, and the author's improvement (no hypothesis on e(b_ci)) is right. Remaining: the two sentences just quoted |
| E2 | Yes. The source says of (78) that it is not a valid inequality and that "all 21 null reductions" pass; the text attributes it correctly |
| E3 | Yes |
| E4 | **No.** The wording asked for is in, but the new Remark 12 again suggests that locking cannot give the case of two incomparable sets. See point 1 |
| G1 | Yes, and the refusal to change the abstract is justified. What the first referee could not confirm I have now confirmed with my own exact program from the printed vector: 1,239 saturated pairs, 140 labels (own complete search, same set as in the file), 9,730 pairs without a violation, 77,811,488 > 77,719,766. The 49-vertex graph gives all 127 printed entropies (own flow program). All five checkers accept, all hashes agree, `test_tamper.py` passes. Not done by me: the 15 merged graphs and the count 4,372 with a program of my own |
| G2 | Yes as far as the text goes. All 15 Lean names in the table exist, once each. I did not read the Lean statements or repeat the replay |
| G3 | Yes |
| G4 | Yes. Putting the two Hubeny-Rota papers in Section 12 instead of 9.1 is fine |
| G5 | **Not yet.** For Theorem 2 the search is now done (point 4) and the red note can be replaced by the credit of point 1. Lomonosov 1985 is still unopened |
| G6, G7, G8 | Yes. The two-line proof of full dimension is right; Corollary 15 rechecked |
| G9 | Yes. My own count: 39, and 21 with the exchange of A and B |
| Suggestion | Yes. Values confirmed by the checkers |
| P1 | Yes. The author's different wording is better than the referee's. But see A2 and A4 below |
| P2, P4, P5 | Yes |
| P3 | Acceptable. h, M, L, w, c have local second meanings; none caused a misreading |
| P6 | Open by instruction (author, AI statement, archive) |
| Five places | Yes. Figure 1 and the "Idea" paragraph help |

## 4. Prior art for Theorem 2: PARTLY KNOWN

The statement was NOT FOUND. The tool (Karzanov-Lomonosov) is known, it is known in this field, and with it the proof takes four steps (point 1). So: "a corollary of the locking theorem; we
did not find it stated". No claim of a new method.
- **Headrick, Held, Herman, arXiv:2008.03197**, whole text searched: "mutual information" occurs only in the name of MMI, no "Bell", "EPR" or "entanglement wedge" statement, superbalance only
  as a reference. They lock right-hand sides to prove inequalities and say this works only without a crossing triple on the right. Nothing on removing a Bell pair, and nothing on inequalities with
  arbitrary other terms.
- **All 31 papers that cite it** (INSPIRE, 22 December), titles only. The nearest by title are 2012.07872 (hypergraphs), 2210.15601 (Aaronson, Pollack), 2403.13283 (contraction maps), 2312.10137 (cycle flows),
  2601.19979 (reinforcement learning), 2610.03929 (quantum covariant bit threads), 2012.05737 (bit threads and distillation). None announces such a statement. I did not open them.
- **Cui et al., arXiv:1808.05234**: "any set of non-overlapping regions can be locked" is their theorem, as 2008.03197 says (page 4). So locking configurations were in this field before 2008.03197.
  The count in step 2 is close in spirit to their splitting into Bell pairs and a rest. I did not find it there, but saw only summaries of that paper this time. Open it before release for "threads between A and B inside the wedge".
- **Multiflow literature** (searches on removing a path while keeping terminal cuts, 3-cross-free families, splitting off; Hirai; Frank-Karzanov-Sebo; 0809.3565): search results only; nothing that keeps all other terminal cuts.
- Nine web searches, summaries written by a machine, so "not found" is weak. Not opened: Lomonosov 1985, Karzanov 1979 and 1984.

## 5. Abstract and introduction, read as a sceptic

Phrases that claim more than is proved or known:
- **A1. "We give conditions under which the answer is yes, for any number of parties."** The question before it is whether S - g b is an entropy vector. Only Theorem 3 answers that. Theorems 1 and 2
  say that certain inequalities cannot obstruct it. Write: "We give a condition on the graph under which the answer is yes, and two conditions on an inequality under which it cannot be an obstruction."
- **A2. "It does not extend to three pairwise non-nested terms ...; explicit examples have nine and eleven parties."** The nine-party example has four pairwise non-nested negative terms, not three. For three, only the
  eleven-party example is proved. Write "three (eleven parties) or four (nine parties)".
- **A3. "the light-cone (majorization) test for time-dependent geometries is the evaluation of the inequality on star graphs."** Proved only for superbalanced inequalities, and only with stars in which two legs
  carry half of the total weight (Theorem 4(ii)). The test itself is first order around the vacuum. One direction is, as Section 12 says, already announced in 2612.19239. Say all three. The same sentence stands in the
  introduction to Section 10.
- **A4. "the entanglement wedge of AB ... has a connected component with two independent cycles."** Say "at least two". If the minimum cut is not unique it holds for every one; the text says so, the abstract does not.
- **A5. "one catalogued seven-party vector stops being realisable".** "Catalogue" means \cite{DB} elsewhere; this vector is from the file of Ju and Czech. That such seven-party vectors exist is their result
  (their graph G_0 already is one). Say that new here is only a certificate that needs no inequality.
- **I1. "Our results are these", bullet on Theorem 2, and "A related statement (Corollary 11) is a short corollary of the locking theorem".** Reads as if Theorem 2 were independent of that theorem. See point 1.
- **I2. "What we prove are restrictions on a possible counterexample".** Sections 9 and 10 are not that. "What we prove about it" is enough.
- **I3. "The locking theorem was brought to this field by Headrick, Held and Herman."** True for the theorem of Karzanov and Lomonosov; the case of non-overlapping regions was used before, in \cite{CHHHSW}.

Checked and fine: "covered by two chains" and "pairwise not nested" do not depend on whether regions are named without B or without the purifier (a chain stays a chain, a crossing pair stays not nested);
"Superbalanced part passes for all pairs"; the N <= 5 paragraph; "contains the tree theorem"; both statements that the six-party question remains open.

## 6. Before release, in this order
1. Rewrite the status of Theorem 2 (point 1), and have the proof given there refereed by someone else.
2. A1 to A5, I1 to I3, and the two sentences around Theorem 4.
3. Open Lomonosov 1985 (for Theorem 3) and Cui et al. (for the count in step 2).
