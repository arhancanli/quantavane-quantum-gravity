> Internal check made inside the project with AI tools on 22 December 2026. It is not peer review or outside review.

# Referee report on `paper/main.tex` (22 December 2026)

Blind report. Read: `LANE_RULES.md` (machine rules), `paper/main.tex` with its two `\input` files, `refs.bib`. Not read: lane notes,
other referee reports, Lean files, `paper/checks`. Outside sources consulted: arXiv 2611.21726, 2508.21823, 2601.09987, 2601.09989,
2612.19239, 2002.04558, 1505.07839, 2102.07535, 1207.6371, 2310.11367, Hirai's note, the Zhang-Cui note, and Crossref.

## Verdict: MINOR REVISION

Theorems 1 to 4 (at most three positive regions; chain; two chains; one cycle), Corollary `cor:shape`, Theorems `thm:startest`,
`thm:nonsb` and all lemmas used for them are correct: I rebuilt every proof and found no wrong step. Both sharpness examples were
recomputed from the printed data and are right. Two sentences on the light-cone test claim more than is proved (E1), one consequence is
stated without its known source (E2), and one statement about a cited paper is not supported by that paper (E3). Everything in the
certificate section that rests on data not printed cannot be refereed from the paper (G1).

Conditions before release: E1 to E3, G1, G2, G4, and the literature search that the draft itself says is still missing (G5).

---

## Errors

**E1. Section 10, sentence after Theorem `thm:startest` ("Part (i) therefore applies to every valid inequality"), and the last clause of
the abstract ("a valid inequality cannot fail it where it applies, superbalanced or not").**
Part (i) has the hypothesis b_co = b_ci = b_oi = 0 for all i in M. A valid inequality need not satisfy it, and then it can fail the test as
defined in `eq:test`:
- Q = i_co (subadditivity) has q_emptyset = q_M = 1, so h = -1 gives -2.
- For a facet of Ju and Czech whose only nonzero Bell coefficient is b_AB = 2 (I checked this for all seven printed ones), take c = A and any
  o other than A, B. Then r_B = -1 and all other r_i = 0, so h(t) = t gives -y_B < 0.

Ju and Czech themselves say (Discussion, on null reductions) that these properties "are not universal features". The reader is told the opposite.
*Correction.* After the theorem: "Part (i) therefore applies to every valid inequality and every pair (c,o) with b_co = b_ci = b_oi = 0 for all i."
Abstract: "... so that a valid inequality passes it for every pair of parties at which its Bell coefficients vanish, and its superbalanced part
passes it for all pairs". Also soften "This settles what the test can say about inequalities that are not superbalanced".
*A stronger statement is available with the same proof and would repair the comparison with \cite{CFWX}.* Lemma `lem:star` does not contain
b_ci. If b_co = b_oi = 0 for all i and b_ci >= 0, then r_i = -b_ci/2 <= 0, F <= 0, and `eq:test` holds for all **nonincreasing** concave h. This is
the weak majorization condition (1.6) of \cite{CFWX}, which covers c = A or B as well, here without assuming a contraction map.

**E2. Section 10.1, last paragraph ("So there are inequalities that pass the test for all pairs and are not valid"), and Section 11, "Light cones".**
This is known and not credited. The converse "passes the test implies valid" is Conjecture 2 of \cite{GHH}. It was disproved in \cite{GHHS1}
(subsection "Counterexample to Conjecture 2"), which also prints a **six-party** superbalanced inequality, its eq. (78), that is not valid although all
21 null reductions, for every choice of purifier, pass. That is exactly the statement made here, already for N = 6. \cite{GHH} mentions the
disproof in a note. Section 11 mentions only Conjecture 1.
*Correction.* Cite it at both places, and say that Q' gives a different source of such examples (for N = 7, from \cite{JC}).

**E3. Section 11, "Light cones" ("The facets of \cite{JC} ... have contraction maps").**
In 2611.21726v1 the printed contraction maps are for inequality (14) and for the six witness inequalities (19) to (24). None is printed for the facets
(25) to (31); there is only a general sentence that inequalities were certified with contraction maps. The inference is not automatic either, since \cite{GHHS2} shows that a valid inequality need not
have an (integral) contraction map.
*Correction.* Either exhibit or check the maps for the seven facets, or write "if they have contraction maps, the result for these pairs is contained in \cite{CFWX}".

**E4 (small). Remark after Theorem `thm:chain` ("the family L *can* contain three pairwise crossing members").**
It always does. B is outside and A inside both sets, so AZ_1 and AZ_2 cross as soon as they are incomparable, and incomparable sets are different from the
empty set and T, so AB crosses both. *Correction:* "contains the pairwise crossing triple AB, AZ_1, AZ_2".

---

## Gaps

**G1. Section 9.1, items (i) and (ii); Section 9.3; Section 9.4.** The 49-vertex graph, the 29 numbers a_J, the 180 sets U_kappa, the 15 six-party graphs and the
programs are not in the paper. A reader cannot check "S* is realised" or "S* - b is not realisable", and the abstract announces the second.
What I could confirm from the printed vector alone, with my own program: I(A:B) = 2 and no other pair has mutual information; 2(S* - b) violates no
instance of subadditivity or monogamy; with purifier B the set Lab has exactly 140 elements, hence 9,730 pairs.
**Not confirmed: item (ii) itself.** I tried to re-derive the non-realisability with my own cutting-plane linear program on the 140 labels. It did not finish: the machine
governor paused it and then killed it at 1071 MB (over the 500 MB lane limit; my program was too large). At that point it had found no contradiction. This is
no evidence for or against the claim. The two sides of `eq:cert2` differ by only 0.12 percent, so the exact integer data matter. Item (i) was not checked at all.
*Correction.* Put the graph and the certificate in ancillary files with a hash, and say in the text what a checker has to do. Until then remove the sentence from the abstract or mark it.
Useful simplification: `eq:cert1` need only be checked for pairs x, y with no third label coordinatewise between them, because the right side is additive
along such a label and the left side is subadditive. This leaves 513 pairs instead of 9,730.

**G2. Remark `rem:lean`.** It cannot be judged from the paper (no repository, no theorem names, replay pending). *Correction:* give the archive, the exact
statement names and the outcome of the replay, or omit the remark.

**G3. Introduction ("For N <= 5 this is always possible, because the cones are completely known").** Knowledge of the cones is not a reason by itself. The
reason is that all their facets other than subadditivity are superbalanced, plus Proposition `prop:dual`. The same fact carries clause (1) of Corollary `cor:shape`.
*Correction:* say so in both places, with the place where the N = 5 list is checked for superbalance.

**G4. Missing sources.**
- The locking theorem has been used in holography before: Headrick, Held, Herman, "Crossing versus locking: bit threads and continuum multiflows"
  (arXiv:2008.03197), and Cui, Hayden, He, Headrick, Stoica, Walter, "Bit threads and holographic monogamy" (arXiv:1808.05234), which also
  discusses splitting Bell pairs off a state. Section 4 and Section 11 cite neither.
- Proposition `prop:data`: functions p_k from the cube to [0, b_k] with prescribed values at the party labels and this Lipschitz condition are, up to
  scale and after adding the terms d_q S(q), a real contraction map in the sense of \cite{GHHS2}. Say so at the proposition.
- Section 9.1: arXiv:2512.18702 announces first steps towards detecting that an entropy vector is not realisable without knowing the inequalities, and
  arXiv:2512.24490 characterises realisability by simple trees. Both belong next to the claim "What we did not find elsewhere ...".
- Section 10.2: arXiv:2602.04888 (graph models for covariant holographic entropy, under a geometric condition) is directly relevant to the static versus
  time-dependent comparison.

**G5. Section 11, red note.** No search was made for Theorems `thm:two`, `thm:cycle` and the examples. The abstract and introduction present them as results of the
paper without that caveat. The multiflow literature on 3-cross-free families and edge reduction is the natural place to look. This must be done before release.
I did not find an earlier statement, but I did not search systematically.

**G6. Section 2.2, definition of a facet.** The zero functional satisfies it, and "multiples ... on H_N" and "up to functionals that vanish on it" are needed only
because the cone is never said to be full-dimensional. The proof of Proposition `prop:dual` is correct as it stands: S and the Bell vector both lie in H_N, so
the vanishing functionals do no harm. *Correction:* require e to be nonzero on H_N, and state that H_N has full dimension 2^N - 1 once a region is identified with its
complement (or that the results hold for any representation of e). Otherwise "the number of positive regions of a facet" looks undefined.

**G7. Proposition `prop:cert`, first line ("Let S be a vector of entropies").** The conclusion is that S is not a vector of entropies of a graph. *Correction:*
"Let S be a real vector on the regions with S(emptyset) = 0 and S(R) = S(P \ R)". The J_kappa should be declared nonempty subsets of P \ {o}. Integrality of a and b is not used.

**G8. Corollary `cor:quant`.** mu is undefined if I_K has no edge, and g - l mu can be negative. *Correction:* "mu = 0 if there is no edge", and write
max(0, g - l mu) <= xi <= g. "The number l does not grow when vertices are deleted" deserves one line, since a component may split: the cycle numbers of
the pieces add up to at most the old one, and at least 1 is subtracted if any piece has a cycle.

**G9. Section 9.4, "21 essentially different ways".** I get 21 only up to permutations of the four sets **and** exchange of A and B; up to permutations alone it is 39.
*Correction:* state the equivalence.

---

## What was checked (so that the authors know what is covered)

| Item | Result |
|---|---|
| Prop. `prop:dual`, Lemma `lem:compare`, Lemma `lem:wedge`, (F1) to (F5), `eq:H` | correct; purifier may be A or B throughout, since only P and complements are used |
| Theorem 1 (three regions) | correct. Farkas data, D >= 0 from the path argument, the bounds (i), (ii), `eq:R`, the three correction steps and all four cases of the bound by rho. D = 0 gives r = 0, n = 0 and is harmless. "Three" is used in step 3 (the intersection bound) |
| Theorem 2 (chain) | correct. Paths may run through other parties; nothing breaks |
| Lemmas `lem:env`, `lem:repair` | correct, including L^t(one) = D/2 and nonnegativity of sigma, tau |
| Lemma `lem:fill`, `eq:coarea`, `eq:C4` (grouped inequality), `eq:C5` | correct; chains with b_Z = 0 and an empty family are harmless; D >= 0 is proved before D/2 is used |
| Theorem 4 (cycle) | correct. The largest xi exists by compactness; the smallest cut is needed only for the strict inequality in Step 1; the count (2-j)-(2 rho - j) is right, including edges with both ends in M; `eq:star` holds for any choice of tight cuts, so choosing them after the assignment of edges is legitimate |
| Corollary `cor:shape` | each clause follows with the stated quantifiers. Clause (4), "at least three negative regions", uses (3) correctly. Clause (5): existence and "every graph, every minimum cut" are both proved |
| Remark `rem:sharp` | value 2 on b_AB and on b_AD confirmed; validity of (14) confirmed by my own exact real contraction map; the counts 8 to 10 and 12 to 15 confirmed for the seven printed facets |
| Four negative regions, nine parties | all 32 cube-edge conditions (all tight), X_i, d_q, incomparability confirmed; S(A) = S(B) = 5, S(AB) = 8; both sides 108, by flows with matching cuts and by enumeration |
| Three negative regions, eleven parties | all 192 cube-edge conditions, X_i, d_q, incomparability confirmed; S(A) = S(B) = 6, S(AB) = 10; both sides 198, by flows with matching cuts |
| G_0 | I(A:B) = 2; both sides of (14) are 152; unique minimum AB-cut of weight 9; I_K has 9 vertices and 10 edges |
| Lemmas `lem:star`, `lem:release`, Theorems `thm:startest`, `thm:nonsb`, Prop. `prop:cond` | correct as stated; (A1) to (A3) are visible and the equation numbers of \cite{GHH} match |
| References | HHR Cor. 2, Bao Prop. 7 and Lemma 6, AHC Thm. 1, (2.11) and Prop. 9, KRTV Thm. 3.1, Chen-Tan Thm. 1, Hirai Thm. 1.1, HCHJ Prop. 3, GHHS1 Thm. 5 and both SciPost entries confirmed. The Russian original \cite{KL} was not seen |
| Not checked | Lean; the 48,782 and 9,417 graph experiments; the 3,807,774 rays; the 4,372 count; the 15 merged graphs; items in G1 beyond those listed |

The printed data of both examples are complete. *Suggestion:* print S(A), S(B), S(AB) and the common value of the two sides, so that a reader can find a slip.

---

## Presentation

**P1. Abstract.** "the condition on the negative terms cannot be weakened to three pairwise non-nested ones" is hard to parse. Proposed: "the bound of two chains cannot
be raised to three". The clause "a connected piece with two independent cycles inside the entanglement wedge" omits that A and B are deleted first; without
that the statement is much weaker than the theorem. The same holds for "the inside of the wedge" in the introduction. The abstract is also too long.

**P2. "The Bell pair can be removed"** is used for a graph (S - g b realisable) and for an inequality (e - (1/2) e(b) i_AB valid). Use two phrases.

**P3. Symbols with several meanings.** K (cut, region), D (party, slack, edge set), P (parties, P(x), P_k), Q (cube, inequality in Section 10), h (function on the cube, concave
function, metric), M, L, w. At least K, D and Q should be separated.

**P4. Purifier.** Say in Section 2.2, not only in Corollary `cor:shape`, that A or B may be the purifier. The naming "side without B" is unusual for this readership.

**P5. Theorem `thm:cycle`, Step 3.** Say at the start that `eq:star` is proved for an arbitrary choice of the C_N and that the choice is made in Step 4.

**P6. Red placeholders** (author, status, data, AI statement, acknowledgements, search) must be resolved. The status note appears twice in the first page.

### Five places where a physicist who knows the entropy cone will get lost

1. **Section 2.4, labels and beta(U,O).** Five formulas without a picture. Add: "vertices of the wedge are sorted by which of the RT regions of AX_1, ..., AX_m contain them",
   a figure of the three-dimensional cube with A and B at opposite corners, and a sentence that G' keeps the outside of the wedge and replaces its inside by this cube.
2. **Proof of Theorem 1, the interval Omega and the "repair".** The reader needs the idea first: the dual solution is a weighted family of cuts; it has to be replaced by
   one that crosses each cube edge of direction i with weight exactly z_i, moving each label by at most rho(x). Say what Farkas' lemma gives in words.
3. **Section 4, the locking theorem.** "Multiflow", "lock" and "cross" arrive in four lines. Relate them to bit threads: a multiflow is a thread configuration, and locking
   R means that the threads saturate S(R). Then the proof is "cut the threads at the RT surface of AB and drop the AB threads".
4. **Section 5, Lemma `lem:repair` and the filling step.** Nothing says why two chains matter. Say that each chain can be merged into one function, that the lemma treats two functions, and
   which step fails for three (Section 6 shows that it must).
5. **Section 9.1, conditions (L1) to (L3) and the certificate.** Explain first that a label records which RT regions contain a bulk point, that (L1) and (L2) are entanglement wedge
   nesting, and that (L3) is what saturation of strong subadditivity forces. Then `eq:cert1` reads as a contraction property restricted to allowed labels.
