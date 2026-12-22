> Internal check made inside the project with AI tools on 22 December 2026. It is not peer review or outside review.

# Response to INTERNAL_CHECK_PAPER_2.md (22 December 2026)
"Done" = the text was changed as asked. Points where I differ are marked DIFFERENT. Numbers are those of the new `main.tex`; the order changed:
| before | now | | before | now |
|---|---|---|---|---|
| Theorem 3 (cycles), Section 7 | **Theorem 2**, Section 4 | | Corollary 11, Remark 12 (locking), Section 5 | Corollary 12, Remark 13, Section 5 |
| Theorem 2 (two chains), Section 4 | **Theorem 3**, Section 5 | | Corollary 18 (shape), Section 8 | Corollary 16, Section 7 |
| Corollary 7 | Corollary 10 | | Sections 9, 10, 11, 12 | Sections 8, 9, 10, 11 |
| Lemmas 8, 9, 10 | dropped | | (39) | (32) |

## 1. Two chains as a corollary of the locking theorem
**Done, in the stronger form.** Theorem 3 now says: for any minimum AB-cut K there is a G', equal to G with some weights inside K lowered, with S'(AX) <= S(AX) - g for ALL X in T, S'(AZ) = S(AZ) - g for Z in F, S'(Y) = S(Y) for all Y in T.
I rebuilt the referee's proof step by step and found no gap. Written out in full in the paper:
- *Largest total extraction.* The empty set and T are put into F first. The pairs (weights c' <= c changed only inside K, xi) with the three properties form a closed and bounded set, since entropies are continuous in the weights. It contains (c,0).
- *Each step starts from a positive g.* The empty set and T in F give S_1(A) = S(A) - xi and S_1(B) = S(B) - xi, and Y = T gives S_1(AB) = S(AB). So I_1(A:B) = 2(g - xi) > 0 if xi < g. K stays a minimum AB-cut, and the step works inside the smallest one, K_1.
- *The multiflow.* {A} is the member AZ with Z empty and {B} is the complement of AT, so only the sets AZ have to be locked.
- *The count* is (26). *The small step* uses Lemma 4 for S(Y). *The end:* xi + d <= g because I(A:B) >= 0 in the new graph.
- *Real weights* in the locking theorem: the limit argument is now given in three lines (Section 5.1), because Headrick, Held and Herman prove the rational case only.

Status: PROVED, given the locking theorem. Checked by the referee who proposed it and by me; the referee asks for one more reader, and that is still to do. The statement without the clause "weights lowered" is proved in Lean without the locking theorem. I reran `lock2_named.py`: same result (xi = g for one, two and three of the Z_k, xi = 0 for all four).

| the referee's list | |
|---|---|
| Section 1 | Done. The bullet says "a corollary of the locking theorem" |
| Remark 12 (now 13) | Done. It says that AB cannot be locked together with two incomparable AZ and that the count (26) takes its place; that Corollary 10 implies (ii) and (iii) of Corollary 12, with the short reason; and that (i) does not follow |
| Section 12 (now 11) | Done, in the referee's words |
| stronger form | Done |
| "Why two chains" | Done: two chains are exactly the condition for locking the sets AZ ("Idea" before the proof) |
| the old proof "may stay" | DIFFERENT: it is dropped with its Lemmas 8 to 10, which nothing else used. Remark 11 says that a proof without the locking theorem exists and is the one in Lean. The construction with labels (Section 2.4) is now only for three regions, as Theorem 1 needs |

## 2. The new steps
Lemma 4: "stay nonnegative" added. The two small points on Lemma 10 fall away with the lemma. The other items needed no change.
**Theorem 4, two sentences. Done.** Introduction to Section 9: "This also gives pairs at which a valid inequality that is not superbalanced must pass." After (32): the condition is sufficient and not necessary, with the referee's example S(co) + S(i) - S(cio) and with
what passing does force, e(b_co) = 0 and e(b_ci) = e(b_oi). I checked both.

## 3. The answers to the first report
**E4. Done now.** The remark no longer suggests that locking cannot give two incomparable sets; see point 1. **G5. Done except Lomonosov.** The red note on Theorem 3 is replaced by the credit. Lomonosov (1985) is still unopened: I looked for a free copy and found none. It keeps its red mark (Theorem 2).
**G1.** Nothing to change. The 15 merged graphs and the count 4,372 were checked by our programs only; the text does not say more. **G2.** I compared the Lean statements `theoremE_graph`, `theoremE` and `three_incomparable_separating` with Theorem 3 and Corollary 10.
They agree, apart from the clause on lowered weights, which Section 10 lists as not formalised. **P3, P6.** As before. The other points were accepted.

## 4. Prior art
**Done.** Section 11 opens with the only four things we did not find in print: Theorem 1, Theorem 2, the examples of Section 6, and the statement (not the tool) of Theorem 3. "We claim no more than that." The former sentences "not found elsewhere" on the certificate, Theorem 4(ii) and Theorem 5 now say that no claim of novelty is made.
**Cui et al. (1808.05234) opened** (web version, searched for the relevant words, those passages read). DIFFERENT from the referee and from our draft: the locking theorem was in this field before Headrick, Held and Herman. Footnote 16 of Cui et al. names it and says that it proves the five-party cyclic inequality. Their (3.30) is
I(A:B) <= 2 N_AB, the estimate in the proof of Corollary 12, and for three regions they place the threads between A and B inside the wedge of AB (Section 3.1). Their Theorem 4 splits a network with three regions into three parts that carry the Bell pairs, so for three regions the removal of a Bell pair is in that paper. For more regions I found no such statement there (word search, not a full reading). Both papers are now credited where they are used.
The search for Theorem 3 in Section 11 (text of 2008.03197, titles of the 31 citing papers) is the referee's.

## 5. Abstract and introduction
| | |
|---|---|
| A1 | Done: one condition on the graph under which the answer is yes, two conditions on a valid inequality under which it cannot be an obstruction. The introduction adds that only Theorem 2 realises S - g b |
| A2 | Done in the abstract, Section 1 and Section 6: three terms with eleven parties, four terms with nine. Section 6 adds that we do not know whether three are enough for nine parties |
| A3 | Done in the abstract and in Section 9: superbalanced inequalities only, first order around the vacuum, stars in which two legs carry half of the weight, and "valid ones pass" was announced before |
| A4 | Done: "at least two", and "for every minimum cut" |
| A5 | Done: "one seven-party vector from the data of Ju and Czech"; that such vectors exist is their result. Section 8.1 says the same and names their G_0 |
| I1 | Done, see point 1 |
| I2 | Done: "What we prove about it holds for every N, except for some computations with particular vectors" |
| I3 | Done, with the credit to Cui et al. described in point 4 |

## 6. The referee's order of work
1: done, the additional reader is missing. 2: done. 3: Cui et al. done, Lomonosov open.

## Changes that no referee has seen
- The order: Theorem 1, Theorem 2 (cycles), Theorem 3 (corollary of locking), sharpness. Clauses (3) and (4) of Corollary 16 are exchanged accordingly.
- The written-out proof of Theorem 3, Remarks 11 and 13, and the paragraph on real weights.
- Section 10: Theorem 3 and Corollary 10 are in the table (`QGE.*`); all statements named there compile; the kernel replay has passed for 23 files and is queued for the three files of Theorem 3 (red mark, to be updated).
- Compiled with tectonic: 27 pages, no overfull line, no undefined reference. All five checkers in `anc/` accept, `test_tamper.py` passes, all 15 hashes of the manifest agree. The files in `anc/` were not changed.

---
*The answer to the first report follows. Its numbers are those of the version before this one (left columns of the table above). Its E4, G5 and last section are superseded by the text above.*

# Response to INTERNAL_CHECK_PAPER_1.md (22 December 2026)
Numbers of theorems and sections are those of the new `main.tex`. "Done" means that the text was changed as asked. Points where I differ from the referee are marked DIFFERENT.
The paper also changed for reasons outside the report; see the end.

## Errors
**E1. Done, in three places.** Abstract: a valid inequality passes for (c,o) if it vanishes on the Bell pairs co, ci, oi for all other parties i, and it can fail at other pairs. Introduction to Section 10: the same in words; "settles" is
gone. After Theorem 4: the condition e(b_co) = e(b_ci) = e(b_oi) = 0 is displayed as (39), with both examples of failure from the report (i_co with h = -1; the facets of Ju and Czech with c = A, h(t) = t). The stronger statement is now part of
Theorem 4(i): if only e(b_co) and e(b_oi) vanish, the test holds for all nonincreasing concave h. The hypothesis e(b_ci) >= 0 of the report is not needed, because a Bell pair is a star graph. The last sentence of 10.2 is restricted too.
**E2. Done.** Conjecture 2 of GHH, its disproof in 2601.09987 and eq. (78) are cited after Theorem 5 and in Section 12. I checked that (78) is superbalanced (exact) and found it nonnegative on 100,000 random star graphs (integers). That it is not valid,
and that all 21 null reductions pass, is taken from the paper. See `checks/tex_vs_anc.py`.
**E3. Done.** Conditional wording in Section 12, and a sentence on which maps are printed: (14) and (19) to (24), not the facets. We did not look for maps of the facets.
**E4. Done.** "Contains the pairwise crossing triple AB, AZ_1, AZ_2" (Remark 12). The claim that the locking theorem gives nothing for two incomparable sets was wrong and is deleted.

## Gaps
**G1. Done.** The data are in `anc/`, with a checker for each file, hashes, and a test that altered copies are rejected (7 files, 103 altered copies, all rejected). Section 9 has a table of the files and says what a checker has to do. The certificate checker is new code. It
finds the 140 labels by its own complete search, and confirms 9,730 pairs, 77,811,488 > 77,719,766, and the 513 pairs of the referee's simplification, which is now in the text. With the file of Ju and Czech it also confirms the count 4,372.
DIFFERENT: the sentence in the abstract stays, because the claim can now be checked.
**G2. Done as far as possible.** Section 11 is new: names of the Lean theorems, versions, axioms, what is not formalised, and the state of the kernel replay. The archive is a decision of the owner (marked).
**G3. Done.** The reason (all facets other than subadditivity are superbalanced, plus Proposition 1) is in Section 1 and in the proof of Corollary 18. The N = 5 list is `anc/facets_five_parties.json`; the checker tests superbalance, not completeness of the list.
**G4. Done.** Headrick-Held-Herman, Cui et al., Hubeny-Rota (two papers) and Zhao are cited, also Frank-Karzanov-Sebo. Remark 14 gives the contraction map behind Proposition 13 explicitly.
DIFFERENT: the two papers of Hubeny and Rota are cited in Section 12 and not in 9.1, since all comparisons are collected there.
**G5. Partly open.** A second search was made (PRIOR_ART_2.md). The cycle theorem and the two examples were not found in print. The old Theorem 3 (two chains) turned out to be a corollary of the locking theorem when all negative regions separate A from B, and the paper says so.
Open: the new Theorem 2 (arbitrary non-separating regions) was found after the search; the survey of Lomonosov (1985) was not opened. Both are marked in red, and no novelty is claimed for Theorem 2.
**G6. Done.** Section 2.2 now proves in two lines that the cone has full dimension, so an inequality is written in one way. A facet is an extreme nonzero valid inequality. The clause about vanishing functionals is gone.
**G7. Done.** S is a real vector with the two symmetries; the J are nonempty subsets of P without o; a and b are real numbers.
**G8. Done.** mu = 0 without edges, max(0, g - l mu) <= xi <= g, and the count for a component that splits.
**G9. Done.** 21 up to permutations and exchange of A and B, 39 without the exchange. I recounted both.
**Suggestion after the table. Done.** S(A), S(B), S(AB) and the common value are printed for both examples (5, 5, 8, 108 and 6, 6, 10, 198) and for G_0 (152). `checks/tex_vs_anc.py` confirms that the printed data agree with the ancillary files.

## Presentation
**P1. Done.** The abstract is rewritten and shorter, A and B are deleted from the wedge in the abstract, the introduction and Section 7.
DIFFERENT: instead of "the bound of two chains cannot be raised to three" it says that the theorem on valid inequalities does not extend to three. The examples are not facets, so they do not show that the bound for facets is sharp.
**P2. Done.** "The Bell pair can be removed from the graph" and "the Bell part can be removed from the inequality", both defined in Section 1.
**P3. Mostly done.** K is only the cut (regions in Section 9 are J, J'). D is only a party (the slack is theta, the edge set is a script E). Q is only the cube (inequalities in Section 10 are e, e_0). The sets P(x) are now Pi(x).
DIFFERENT: h, M, L, w and c keep a second, local meaning. In Section 10, h and c are the notation of the cited papers; the others are far apart in the text and defined where they are used.
**P4. Done** in Section 2.2, with a sentence on the naming. **P5. Done.**
**P6.** The status note appears once. The other placeholders stay by instruction: author, AI statement, acknowledgements, release of data and Lean files, repetition of the searches.

## The five places
1. **Labels. Done.** Explanation in words and Figure 1 (the cube).
2. **Theorem 1. Done.** A paragraph "Idea" before the proof says what Farkas' lemma gives and what the repair does.
3. **Locking. Done.** Multiflow, bit threads and "lock = fill the RT surface" in Section 5.
4. **Two chains. Done.** Paragraph "Why two chains" in Section 4, with the step that fails for three.
5. **Labels in Section 9. Done.** (L1), (L2) are entanglement wedge nesting, (L3) is saturation of strong subadditivity.

## Changes that no referee has seen yet
- **Theorem 2** (Section 4) replaces the old Theorems 2 and 3. It allows arbitrary non-separating regions. Its inequality part is the one the referee checked, with one simplification: Lemma 10 replaces the old filling lemma. Parts 2 and 3 of the proof (a small step, then repetition) are new. A report on
  the lane version (QG1_LANE7.md, section 1) is pending. It is not in Lean; the one-chain case and the two-chains case without non-separating negative regions are.
- **Corollary 11** (no three pairwise crossing negative regions) is stated as a corollary of the locking theorem, with credit to Headrick, Held and Herman for the method. **Lemma 4** was a step in the proof of the cycle theorem before.
- **Corollary 18**: the clauses on negative regions are now one: three pairwise incomparable negative regions that separate A from B. It implies the two clauses asked for first (two incomparable; three pairwise crossing).
