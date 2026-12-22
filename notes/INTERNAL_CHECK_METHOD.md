> Internal check made inside the project with AI tools on 22 December 2026. It is not peer review or outside review.

# Referee report on METHOD.md (sections 1 to 6) and hec6/method/verify_cert.py   (Tue 22 Dec 2026, 14:15 to 14:45)
Independent referee. Own programs in hec6/referee_method/ (attack.py, test4.py, holes.py, onelabel.py, row1.py, verify_hard.py, last.py, with logs).
From hec6/method I read or ran only verify_cert.py and make_cert.py; meaning.py was printed on screen once, and row1.py is my own rewrite of its check.
Labels: PROVED = I checked the written proof line by line. EXACT = integer check by my program. NUMERICAL = floating point.

## Verdicts
| statement | verdict |
|---|---|
| Theorem A: monotone, disjoint exclusion, saturation rule, merging | ACCEPT |
| "Choice of purifier" remark | ACCEPT WITH FIXES (fix 1) |
| Theorem A' (more saturations; not used by any certificate) | ACCEPT WITH FIXES (fix 2), proof read only |
| Theorem B: edges by subdivision, one linear program | ACCEPT |
| Theorem C(i),(ii): certificate, complete list | ACCEPT |
| Theorem C(iii),(iv): thinned list, face, adding M q | ACCEPT WITH FIXES (fix 3) |
| Theorem D: column generation, mathematics | ACCEPT WITH FIXES (fix 4) |
| Section 0 item 4 and section 5, "no wrong verdict path", 'Verdict "not" ... sound' for colgen2.py | **REJECT**: a wrong "not" was produced twice (section C below) |
| Proposition E: safety rule | ACCEPT |
| The "threshold 0.001 is safe if" rule after Proposition E | ACCEPT WITH FIXES (fix 5) |
| verify_cert.py on well-formed input | ACCEPT |
| verify_cert.py on any input | **REJECT as it stands**: it accepted four false certificates; fix 6 closes all four |

## A. The mathematics, point by point
**Theorem A.** (a) to (d) are right. J-cuts are closed under the needed set operations: for J inside K, X&Y is a J-cut and X|Y a K-cut; for J, K disjoint, X-Y is a J-cut and
Y-X a K-cut. Merging is right because a cut of the merged graph pulls back to a cut of the old graph of equal weight, and W_J is a union of classes.
- Zero-weight edges and disconnected graphs: only w >= 0 is used. The smallest minimum cut is the intersection of finitely many minimum cuts, connected or not.
- Zero entropies: S_i = 0 gives S_{J|i} = S_J, hence more saturated pairs and a shorter list. No step divides by an entropy.
- A party with no boundary vertex: its W_i is empty, no vertex gets its label, and the added isolated label vertex changes nothing.
- Two parties cannot be merged: their labels differ.

**Theorem B.** Subdividing never lowers a cut: a set that separates x from y separates x from z or z from y, for every set of labels, not only for the C_J. The cost of C_J is
unchanged because z_J lies between x_J and y_J. It ends because Hamming distances are positive integers that drop.

**Are all cuts covered?** Yes. A "yes" needs every J-cut inside L, and (2) asks for all of them. A "no" uses only the finitely many cuts U_c, and each is a true constraint: in
any realising graph the preimage of U_c under the label map is a J_c-cut. Vertices with labels outside the list cannot exist, by Theorem A, provided the list is all of Lab(S).

**Theorem C.** (C1) on E(L) gives (C1) on all pairs: along a chain the right side adds up exactly and the left side obeys the triangle inequality. For a list thinned by the saturations of S:
if S were realisable its own graph would live on Lab(S), so the program would be feasible. Hence "infeasible" proves S is not realisable. There is no circularity. The inequality is
claimed on the right face only, once the frame is named (fix 3).

EXACT tests (attack.py, own label enumeration and brute-force cuts):
- 250 random graphs with zero weights, isolated parts, repeated and missing parties, all choices of purifier: 1,025 frames, 613 with a zero entropy. Labels outside Lab(S): 0. Entropies changed
  by merging: 0. Entropies changed by subdividing through random labels: 0. C_J not minimum: 0. (Merged graphs above 15 vertices were skipped in the entropy comparison, not in the C_J one.)
- The verifier's label list against brute force on 400 vectors (103 with a zero entropy): 0 differences. |Lab_N| = 4, 12, 81, 2646 for N = 2..5 confirmed.
- Section 4 illustration recomputed (row1.py): 4,372 of 200,000 rays have e < 0, one ray has q = 0 and none of them is negative, least M on the list 518.95. All as stated.
  The target is the SECOND data line of the file (row 1 counting from 0) minus one Bell pair on parties 0,1, scaled by 2. State this numbering in the text.

## B. Corrected text
**Fix 1 (purifier).** Replace "add nothing ... is right and loses nothing" by: "Theorem A holds in every frame (a frame = a choice of purifier), because the relabelled vector is again an entropy
vector; so any single frame gives a complete list and the shortest may be used. The labels of different frames are different objects: in the frame of party o, a region J that holds the old purifier
is the complement of a region K with o in K, and W_J is then the complement of the LARGEST minimum K-cut of the old frame. Labels, saturated pairs, cuts and inequality must therefore all be taken in one frame. Saturated
weak monotonicity gives no new label rule by this argument, but it does forbid edges between W_J & W_K and the outside of W_J | W_K (Theorem A'(ii))."
**Fix 2 (A').** Add: "for every R with b_R > 0, and with f_R(label of party i) = 1 iff i is in R."
**Fix 3 (C(iii),(iv)).** Add: "Sat(S), Sat(S'), q and F_S are taken in the frame of the certificate. The saturated pairs of another frame define another face, and nothing is proved there." For the row 1 certificate
(purifier 1) the two frames have 1,239 and 937 saturated pairs, so this matters. I found no ray that breaks the statement in the wrong frame; the proof just does not cover it.
Also say in the text, not only in the proof: "infeasible implies S not realisable needs Lab(S) inside L; for a partial list it says nothing".
**Fix 4 (D).** The weights b_c dt in the proof of (iii) can be irrational, so it gives real multipliers; infeasibility follows anyway. When is a verdict justified?
YES: an exact integer graph whose entropies equal S. NO: a certificate on the complete list Lab(S), or a joint extension as in (iii). "No label helps" remains unproved as a NO. Honest
remark to add: I looked for a counterexample and found none. On 105 realisable vectors (N = 3, 4, 5) no certificate on the party labels survives every single label (NUMERICAL, onelabel.py;
control: it does find one for GHZ vectors, which are outside).
**Fix 5 (threshold).** Proposition E is about v, computed from the duals. inout and colgen2 test the solver's PRIMAL value lo, which need not equal v to the last digits, and solver tolerances
apply to a rescaled problem. Replace by: "compute v and rho from the returned duals and test v > rho * sum S_J, with rho = max(0, largest violation). The threshold on lo is a heuristic." The last sentence of section 6 (only certificates count) is right.
Section 5 is out of date in one place: colgen2.py now checks the solver status; inout.py and rt.lp still do not.

## C. colgen2.py: the rejected claim, with the broken step
**Broken step:** some_types sets complete = (returncode != 3). Any OTHER failure of the label program gives an empty list that counts as complete, and it even wins the choice "shortest list". Then no unused label
is left, and an infeasible program on the party labels alone is reported as "not".
Reproduced (holes.py) on the star with legs 2,1,1,1,1, which is realisable by construction and correctly solved as integers:
1. the same vector written as floats: status 'not', lo 2.0, types 0;
2. the label program killed once, in one of the five frames: status 'not', lo 2.0, types 0. On this machine the governor does kill processes, so this can really happen.
**Fix:** `if r.returncode not in (0,2,3): raise RuntimeError(...)` in some_types and rt.types, and require the N+1 party labels to be in the list. Audit rule for old runs: a "not" with types = 0 is void. A search of the lane's logs
and json files found no such entry.
Two more defects, not wrong verdicts:
- A vector that violates strong subadditivity makes colgen2 crash (TypeError in CG.__init__) instead of returning 'SSA'.
- The author's guess about pruning is confirmed: with all 81 labels allowed colgen2 timed out on 9 of 12 outside vectors (30 s each). With the pruning line switched off it said "not" on 9 of 9, in 3 to 12 s.

## D. verify_cert.py
**Accepted false certificates** (targets realisable by construction, printed VALID):
1. target[0] = -1, alpha on region 0, no cuts: "0 > -1".
2. target[0] = +1, one cut for region 0 with empty side: "1 > 0".
3. one extra entry -5 at the end of the target, alpha on region 2^N: "0 > -5".
4. one entry written as a float: legs 2^53, 1, 1, 2^53+2, first entry 9007199254740992.0; the left side is rounded down. With integers only the same file is rejected.
Also: a purifier index outside 0..N is accepted (harmless, it acts as "no relabelling"); INVALID still ends with exit code 0; the target is not printed, so a certificate for ANOTHER vector looks the same: always
compare the target with the intended vector.
**Well-formed input** (2^N non-negative integers, entry 0 equal to 0, indices in range): I find no false acceptance and the check is complete. The label list is its own, all pairs are tested, wrong sides
at the party labels are refused, signs are right, duplicated entries only add up, and an empty cut list cannot win since the left side is >= 0. Acceptance is then exactly (C1), (C2) on Lab(S).
Attacks: 632 mutated files with realisable targets, 0 accepted (most died early at the party-label check, so this is a weak attack); 272 reuses of good certificates on other four-party targets, 142 accepted, 0 of them inside the cone.
**Fix 6.** Before `verify`: N an int in 2..7, purifier an int in 0..N, target a list of exactly 2^N entries, each `type(x) is int` and >= 0, target[0] == 0; every region index in 1..2^N-1; every side below 2^(number of labels);
print the target; exit code 1 on failure; report a strong subadditivity violation as its own verdict. Done in hec6/referee_method/verify_hard.py: accepts 37 of 37 good certificates, rejects all four above.

## E. The "no" side on four parties (test4.py, seed 1, log test4.log, DONE 14:38)
Cone: 10 subadditivity and 10 monogamy facets under all relabellings with the purifier. Every outside vector violates a proven inequality; every inside vector is a sum of star graphs up to the relabelling. So both truths hold without using completeness of the facet list.
"Near" means one extreme ray away from a point on a facet, up to 20 times larger; largest entropy 862.
| vectors | number | colgen2.py | make_cert.py + verify_cert.py |
|---|---|---|---|
| inside (near a facet, on a facet, sparse, a party with entropy 0) | 48 | "realisable" 48, each with an EXACT integer graph (own flow) | 16 tried: "realisable" 16, no certificate |
| outside, strong subadditivity holds | 34 | "not" 25, timeout 9, wrong 0 | 34 certificates, 34 VALID, 34 pass my second check |
| outside, strong subadditivity broken | 22 | crash 22 (section C) | "SSA" 22, no certificate exists in this format |
Eleven of the 34 have a zero entropy. For 3 of the 34 the raw inequality is negative on some extreme ray of the four-party cone, always off the face F_S: Theorem C(iii) in its smallest setting.
Limits: only 2 of the 34 come from the lower-dimensional-face class (the other 10 broke strong subadditivity). All 34 break monogamy, so nothing here tests an inequality that is genuinely five-party; that needs N = 5.
Running form: one process, nice 10, detached, own gate at load 60. The form `python -I <absolute path>` is one the governor does not pause.

## F. What may be said now
- A certificate that passes verify_hard.py, for the intended target, proves that S is not realisable. This holds for the three certificates in hec6/method (rechecked).
- A bare "not" from colgen2.py or inout.py proves nothing.
- A raw certificate inequality from a thinned list may be stated only on the face F_S in the certificate's frame.
