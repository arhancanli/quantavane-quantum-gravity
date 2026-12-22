# Dated log, 22 December 2026
Each line says what was known at that hour. Later lines correct earlier ones; STATE_QG1.md has the current state.
PROVED = full proof written. HAND = sketch. NUMERICAL = floating point or sampled.

## The method (22 Dec, ours; prior-art check so far: Avis-HC 2023 bound, 2512.18702, 2512.24490, 2601.19979, 2612.19239)
Label a vertex of a realising graph by x_J = 1 iff it lies in the smallest minimal cut of region J. Then x is monotone,
disjoint regions exclude each other, and x_{J|K} = x_J or x_K whenever S_J+S_K = S_{J|K}+S_{J&K}. Merging equal labels
keeps every min cut. With no saturation this gives 1,422,564 labels for six parties (the published count); for the
undecided rays it leaves 65 to 97. An edge may be subdivided through any label between its ends, so few edges are
needed. One linear program then decides realisability, both ways.

## Results (each line says who had it first)
- Rays 110, 145, 168 of the six-party subadditivity cone ARE realisable: exact integer graphs, two programs
  (hec6/exact_graph.py for 110, hec6/verify_flow.py for all six). He-Lee-Ooguri (2601.19979) judged them likely not
  realisable. NOT OURS TO CLAIM: all six are already in Hernandez-Cuenca's catalogue at commit 695490ac.
- 88,161 known six-party facets, every relabelling, against the six rays: no violation; GHZ control is cut off.
- All 3,807,774 catalogued six-party extreme rays scanned: the only one with I(i:j) > 0 is the Bell pair. Evidence
  (not proof) that superbalance holds at six parties.
- Ju-Czech's seven-party graph fails Bell extraction on its own vertices (gap 0.2105), as it must. Of its 15 six-party
  merges 11 pass; D+F, E+G and E+F pass once extra vertices are allowed; D+G is the mirror image of E+F.
- The solver says NOT realisable for Ju-Czech catalogue row 1 minus its Bell pair (LP bound 0.056) and realisable for row 1
  itself: an independent numerical check of their seven-party claim on that row. Full QG1 state: STATE_QG1.md.

- 22 Dec 12:5x: hec6/colgen.py (column generation over vertex types: start from the 7 terminals, price which types help).
  E+F fell from 151 s and 243 vertices to 0.3 s and 31 vertices. All 39 hill-climb targets (up to 1,362 types) are
  REALISABLE, each with an EXACT integer graph checked by a separate max-flow program (hec6/exact39.py, 39 of 39,
  denominators 1 and 2). This includes #22, which had timed out in the first batch.
- Caution: when the method says "not realisable" it must have used the whole type set. Row 1 minus Bell at seven parties: the
  full solver says not (0.056); colgen reached all 140 types without a graph but hit its time limit before a verdict.
- Next: hec6/merge_hunt.py, merges of the 200,000 catalogued seven-party rays down to six parties, exact check on each success.
- 22 Dec 12:28, QG3 first test (lcc/lcc_test.py, lcc/OUTPUT_lcc_test.txt; NUMERICAL, sampled sizes): the seven published
  non-superbalanced seven-party facets (2611.21726 B.3) have Bell value 2 on A|B and 0 on every other pair, and pass the
  light-cone majorisation test for all 30 ordered pairs (15 unordered) where the vacuum saturates.
- 22 Dec 14:1x, QG3 lane 1 (QG3_LANE1.md), refereed (INTERNAL_CHECK_QG3.md).
  PROVED (combinatorial, accepted): the light-cone test is the inequality evaluated on a star graph, so every valid static
  inequality passes it wherever the vacuum saturates, superbalanced or not; minus its Bell part it passes for every pair.
  CONDITIONAL (Theorem 3, restated): the physical statement, at first order around the vacuum, rests on assumptions A1-A3. They can
  hold together when the outer regions do not touch. For regions sharing an edge in d >= 3 they fail as first written: "every
  light-cone configuration" is WITHDRAWN (d = 3 extra term is >= 0 by hand; d >= 4 partly open).
  The coordinator's earlier divergence argument had four gaps and is WITHDRAWN. Seven facets: 28 of 28 unordered pairs over all
  sizes, 21,420 exact certificates, two programs. Not ours: see PRIOR_ART.md items 4 and 5.
  Meaning: this test can never separate the static and time-dependent cones.
- 22 Dec 13:1x, proof lane 1 (QG1_LANE1.md): CLAIM(5) still OPEN. Theorem A (PROVED, referee ACCEPT WITH FIXES 13:17, fixes applied; not yet in Lean): a facet with a positive
  Bell value on A|B, other than subadditivity, has at least FOUR distinct positive regions separating A from B. Consistent with
  all seven published seven-party facets (they have 8 to 10). Four is sharp for valid inequalities, not known sharp for facets. Missing: Lemma M.
- Merges of the published seven-party counterexamples down to six parties (merge_hunt.py): first run 18 targets, 17 realisable with
  exact integer graphs, 1 unsettled; second run (13:22) 168 targets, 154 realisable with exact integer graphs, 14 hit the 60 s
  limit. Rerun of the unsettled ones with
  hec6/colgen2.py (warm starts, pruning; cases that timed out now take 5 to 80 s): ALL 17 unsettled targets now
  realisable with exact integer graphs (14:0x). Running: hec6/hunt_solo.py, data/solo_3001.jsonl, solo_3002.jsonl.
- Tree caution on the 3.8M scan: tree graphs can never show the effect. In a sample of 265,280 stored catalogue graphs about 4%
  are trees and 96% have loops, but a ray stored with loops may still have a tree form, so the scan stays weak evidence.
- NOT VALIDATED, do not quote: seesaw.py, ratio.py (search), tight.py, family.py look for failures with four positive regions on
  a 32-vertex cube. The DETECTOR ratio.extract is right (it gives 0 on the Ju-Czech graph, as an extreme ray must), but none of the
  searches finds that known failure from random starts (0 hits in about 270 tests), so their silence at five terminals means nothing.

- 22 Dec 14:05, prior art (PRIOR_ART.md): nobody found with CLAIM(5), Theorem A or the one-shot linear program. CREDIT OWED: labels and
  merging = Avis-Hernandez-Cuenca 2102.07535; the saturation rule = the catalogue's code (17 Oct 2026); star-graph identity, special
  cases = Zhang-Cui note, Physics Commons #3073; light-cone test for balanced inequalities with a contraction map = 2601.09989;
  the check that all 88,160 catalogued facets are superbalanced = #3073. Claim only what PRIOR_ART.md lists as NOT FOUND.
- Theorem L (new, proved, see STATE_QG1.md).
- Further caution on the 3.8M scan: part of the catalogue was found by a search that only treats targets with every pair mutual
  information zero, and such rays could never have been counterexamples.

- 22 Dec 14:2x, METHOD.md (referee pending): the decision method proved. EXACT: Ju-Czech row 1 minus its Bell pair is NOT realisable,
  integer certificate 77811488 > 77719766 on 140 labels, accepted by three separate programs (method/verify_cert.py,
  coord_cert.py and the generator). Any "not" now needs such a certificate. A certificate made with labels thinned by S's own
  saturations proves S unrealisable but is an inequality only on one face: do NOT publish raw certificates as inequalities.
  Novelty is smaller than first thought: merging, the label count and the dual side are known, and the single LP is a short
  corollary of Bao et al. 2015, Lemma 6. Only the saturation thinning as used here was not found.
- Code audit fixes (14:2x): exact39.check now compares the graph with its target; colgen2 treats an unsolved LP as no verdict.

- 22 Dec 14:5x. Theorem A PROVED IN LEAN 4 (lean/, LEAN_THMA.md; standard axioms only; kernel replay not done, needs 11 GB: Kaggle).
  Theorems C and W added (STATE_QG1.md). Decision method refereed (INTERNAL_CHECK_METHOD.md): theorem ACCEPT; code faults found and fixed:
  a killed label lister could look like an empty list (false "not"), and mixed HiGHS thread settings made the solver refuse to run
  and report 0 (false "realisable", four cases, now exact). No earlier result used an unchecked answer. verify_cert.py accepted four
  malformed files: use referee_method/verify_hard.py. Outside test, four parties: 34 of 34 certificates valid.
- Merge hunt with exact graphs up to 14:43: 152 of 155 (solo_3001, solo_3002), 3 realisable without an exact graph yet.

- 22 Dec 15:0x: merge hunt with exact graphs packaged for a larger run (hec6/kaggle_hunt/). No result yet.

- 22 Dec 15:1x: Theorem C PROVED IN LEAN 4 (LEAN_THMC.md, lean/QGC*.lean; standard axioms only; the Bell-positivity hypothesis is not needed).
  Kaggle qv-qg-replay-2212 (GPU session, private; lean/kaggle_replay/): fresh build and leanchecker replay of Theorems A and C.
  Theorem W refereed (INTERNAL_CHECK_W.md); its Lean proof and the paper draft (paper/) are in progress.

- 22 Dec 15:3x. Theorem D PROVED IN LEAN 4 (LEAN_THMD.md, lean/QGD*.lean). Lane 5 (QG1_LANE5.md): its searches have NO control hit, so their
  zeros count for nothing. Running instead: hec6/lane5/facets_flow.py (one exact flow LP per case), the seven published facets with one terminal emptied (42 valid five-terminal
  inequalities), Bell part removed, one LP each. Controls passed: 7 of 7 witness inequalities valid, 7 of 7 violated after removal. A violation
  among the 42 would refute CLAIM(5).

- 22 Dec 15:3x. Theorem W PROVED IN LEAN 4 (lean/QGW*.lean). So A, C, D, W are in Lean; L is in progress by a new route. Paper draft: paper/main.pdf
  (23 pages, internal; blind referee and a second prior-art search running).

- 22 Dec 15:4x, second prior-art search (PRIOR_ART_2.md): the two-chains theorem (D) is KNOWN IN SUBSTANCE, a short corollary of the 1978
  locking theorem; the same argument gives the stronger Theorem K (STATE_QG1.md). The paper's remark that locking "gives nothing" there is
  wrong and must go; cite Headrick-Held-Herman 2008.03197. Not found in print: Theorem A, Theorem W, the sharpness examples. Theorem L is
  a corollary of locking too. Paper rewrite waits for the blind referee.

- 22 Dec 15:39: independent replay on Kaggle PASSED for Theorems A and C (fresh Mathlib build, 0 errors, standard axioms, leanchecker exit 0;
  lean/kaggle_replay/out). Version 2 with all five theorems (A, C, D, L, W and Dilworth, 23 files) is queued.
- The 42 emptied-facet checks moved to Kaggle (hec6/lane5/facets_kaggle, qv-qg-facets-2212): 3 done locally, all still valid.

- 22 Dec 16:10: independent replay PASSED for all Lean theorems (A, C, D, Dilworth, L, W; 23 files; lean/kaggle_replay/out).
- 22 Dec 16:0x: Theorem E (STATE_QG1.md) sharpens the target: three pairwise incomparable separating negatives, 15 types at five terminals.
  Lane 6 (two-loop wedges) is on hold, see the end of STATE_QG1.md.

- 22 Dec 16:3x, second paper referee (paper/INTERNAL_CHECK_PAPER_2.md): no mathematical error. Theorem E is a corollary of locking plus small steps, so
  claim it as such. What rests on nothing known so far: Theorem A (four positive regions), Theorem W (one loop), the sharpness examples.
  Theorem E is in Lean 4 (LEAN_THME.md); replay of all 26 files queued.

- 22 Dec 16:44, paper draft version 3 (paper/main.pdf, 27 pages): own results first (Theorem 1 = A, Theorem 2 = W), two chains as a corollary of
  locking (Theorem 3 = E, stronger form; the printed proof checked line by line by the coordinator). Checkers in paper/anc all accept.
  Before any submission: Lomonosov 1985 unopened, the 31 papers citing 2008.03197 seen by title only.

- 22 Dec 17:02: independent replay PASSED for all 26 Lean files, Theorem E included (lean/kaggle_replay/out). Every theorem in the paper that is
  stated as formalised has now passed it.

- 22 Dec 17:04: the 42 emptied-facet checks are DONE (Kaggle, hec6/lane5/facets_kaggle/out/facets.jsonl). Each of the seven published seven-party
  facets with one of its six other parties emptied stays valid after its Bell part is removed: 42 of 42, one LP each over the full label set,
  minimum 0 to within 4e-9. Controls 14 of 14 right (7 valid, 7 known failures caught). NUMERICAL (interior point, no rational certificates).
  Scope: only these seven facets, and only this way of going from seven parties to six. No six-party counterexample arises from them; this is
  not evidence about other inequalities.
