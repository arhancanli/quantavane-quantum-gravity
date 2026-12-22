# Prior art, second search (Tue 22 Dec 2026, 15:30 - 15:40)
Labels: PROVED / HAND / NUMERICAL as in LANE_RULES. [read] = I read the statement in the paper. [snippet] = seen in a search result only.
P = all parties with the purifier, T = P without A, B. Two sets cross if X-Y, Y-X, X&Y and P-(X|Y) are all nonempty.

# TOP: WHAT CHANGES A CLAIM IN paper/main.tex

**1. Theorem two (two chains) is a short corollary of the locking theorem. The remark at line 290 ("the locking theorem gives nothing") is wrong.**
The remark puts AB into the locked family. For Theorem two that is not needed, because its part (c) asks only S'(Y) <= S(Y).
PROVED below, given the locking theorem for real weights (Hirai Thm 1.1). Not refereed.
- Lock L = {A}, {B}, and AZ for Z in F. One-element sets cross nothing. Sets AZ, AZ' in the same chain are nested, and among three sets from two chains two
  are in the same chain. So L has no three pairwise crossing members, and every graph G has a multiflow f that locks L.
- Let H be the graph on P alone with weight f_pq on pq. Each path of value counted in S_H(R) uses an edge of every R-cut, so S_H(R) <= S_G(R) for ALL R, with
  equality for R in L.
- 2 f_AB = S_H(A) + S_H(B) - S_H(AB) >= S(A) + S(B) - S(AB) = 2g. So the weight of AB in H can be lowered by g. Call the result G'.
- (a) S'(AX) = S_H(AX) - g <= S(AX) - g, for every X. (b) S'(AZ) = S(AZ) - g for Z in F, with equality. (c) S'(Y) = S_H(Y) <= S(Y). QED
So G' has no inner vertices at all. Lemmas env, repair and Filling are not needed for Theorem two. The theorem itself stays true, and so does the Lean statement.
Theorem three, Theorem chain and Theorem cycle are not affected: Theorem chain allows arbitrary negative Y,
and its proof needs AB locked to get S'(Y) = S(Y) for all Y.

**2. The same argument proves more. Suggested replacement for Corollaries two and twoneg and for item (4) of Corollary shape.**
PROVED (same status). Let e be a combination whose negative regions, of any kind, contain no three pairwise crossing members. Then:
 (i) e is valid if and only if e(b_pq) >= 0 for every Bell pair pq;
 (ii) if e is valid, e - (e(b_AB)/2) i_AB is valid; doing this for all pairs, e = (a valid superbalanced inequality) + sum of (e(b_pq)/2) i_pq;
 (iii) a facet that is not a multiple of a subadditivity i_pq and has such negative regions is superbalanced, for every N.
Proof. Lock the negative regions and all one-element sets. Then e(S_G) >= e(S_H) = sum_pq f_pq e(b_pq). This gives (i). With f_AB >= g and all e(b_pq) >= 0 it
gives e(S_G) >= g e(b_AB) = (e(b_AB)/2) i_AB(S_G), the first half of (ii). The new inequality has only {A}, {B} as additional negative regions, so the step can be repeated.
New item (4): **a counterexample has three pairwise crossing NEGATIVE regions.** This implies the present item (4). Item (3), not a chain, stays separate.
For regions that separate A from B, "cross" is the same as "incomparable" (A is in both, B in neither). So the two-chain hypothesis is exactly the
locking condition, by Dilworth.
The hypothesis is needed in (i): S_A+S_B+S_C+S_ABC >= S_AB+S_BC+S_CA is 0 on every Bell pair, its negative regions cross pairwise, and it fails on the star with four
unit legs (4 against 6).

**3. Cite Headrick, Held, Herman, "Crossing Versus Locking: Bit Threads and Continuum Multiflows", arXiv:2008.03197, Commun. Math. Phys. (2022).** Not in refs.bib.
They already use the locking theorem on the negative side of holographic inequalities. [read, introduction] "The regions on the right-hand side of the dihedral
inequality (1.4) are crossing triple-free. Thus, if our conjecture is correct, this inequality can be proved using bit threads". And: "every other known
holographic entropy inequality does have a crossing triple among its right-hand side terms, and thus cannot be proved this way." So the METHOD is known in this
field since 2020. The conclusions (i)-(iii), about Bell pairs and superbalance, I did not find there. They are immediate, so claim them as corollaries only.

**4. Section credit, the flagged sentence.** The search it asks for is done. Suggested content: Theorem two is a corollary of [KL], method as in Headrick-Held-Herman;
no earlier statement of the sharpness examples or of Theorem cycle was found (searches below).

# CHECK OF POINT 1 (NUMERICAL, floating point LP)
prior_art/two_chains_locking.py, log next to it. It tests whether the weights f_pq exist (equality on L, <= elsewhere), on random graphs with 4 inner vertices and g > 0.
| family | t = 4 | t = 5 |
|---|---|---|
| two random maximal chains | 400 of 400 feasible | 150 of 150 |
| random families without crossing triple, any regions | 400 of 400 | 150 of 150 |
| control: all AZ with Z of size 2 | 62 feasible, 338 infeasible | 11 feasible, 139 infeasible |
f_AB >= g in every feasible case. On the paper's nine-party graph (2g = 2 reproduced): every 2 of the four Z_k are feasible, 3 of the 4 triples are infeasible, and all
four together are infeasible, as Section sharp requires. The random families contain {A} and {B}. This is a check of the hypothesis bookkeeping, not a second proof.

# ITEM BY ITEM
| item | verdict |
|---|---|
| 1. Two-chains theorem | KNOWN in substance: corollary of Karzanov-Lomonosov. As a statement about Bell pairs: not found in print |
| 2. Failure for three incomparable negatives | PARTLY KNOWN: the locking analogue is known; the statement in the paper NOT FOUND |
| 3. Cycle theorem | NOT FOUND |
| 4. Six-party superbalance | nothing new; no proof and no counterexample found |
| 5. Locking theorem | exact statement found in two secondary sources; original not seen |

**1.** See the top. Bisubmodular and skew-supermodular covering (Frank-Jordan, Nutov, Hirai 1509.08575) and sandwich theorems: the search gave covering results with
min-max formulas, none on this question. Not needed after point 1.

**2.** Headrick-Held-Herman, Thm A.4 [read]: "Let n be an integer >= 4, and I containing {I, J, K} a family of subsets of [n] such that I, J, K are pairwise crossing. Then there exists
an inner-Eulerian integral network N with terminal set T = [n] on which I cannot be locked by any path set." They credit Karzanov and Pevzner 1979 (in Russian).
This does NOT imply Section sharp. It denies one multiflow with equality on the family. The paper denies every graph G' with (a)-(c), inner vertices allowed. The difference is
real: for N <= 5 crossing triples of separating regions exist, yet the Bell pair can always be removed. So the nine- and eleven-party examples keep their content.
Say in the paper that the threshold "three" is the locking threshold, and that the examples show it is also the threshold for validity if N is not bounded.

**3.** What was searched: subtracting an A-B flow that keeps terminal cuts; a path that meets every tight cut once; unicyclic or pseudoforest terminal cuts and mimicking
networks; negative edge between terminals; splitting-off that keeps terminal cuts; holographic graph models with one cycle. Nearest, none of which contains it:
- Ju-Czech 2611.21726, Supplement A: trees (already credited).
- Chakrabarti-Fleischer-Weibel 1203.4041 [snippet]: tight cuts when the cut condition suffices, series-parallel supply graphs. It is about routing, not about keeping all terminal cuts.
- Hubeny-Rota 2512.24490 [snippet]: an entropy vector with SA and SSA is realised by a simple forest iff the line graph of its correlation hypergraph is chordal.
  Trees only. Consider citing it next to the tree theorem.
- Headrick-Held-Herman, footnote 21 [read]: if the network is planar with all terminals on the exterior and the sets are contiguous spans, the family can be locked. A different condition on the graph.
- Mimicking networks for bounded treewidth and planar graphs (1207.6371, 1702.05951 [snippet]): size bounds only.
Caution: older work on edge-disjoint paths may use other words, and Lomonosov's 93-page survey (Discrete Appl. Math. 11 (1985) 1-93) was not opened.

**4.** State on 22 Dec, 15:33.
- 2611.21726 is still v1 (16 Nov). 2612.19239 is v1 (11 Dec), 2601.09987 is v2 (16 Oct), 2508.21823 is v4. In the arXiv listing of "holographic entropy", superbalance and
  superbalanced (60 entries, newest change first, titles only) nothing after 11 Dec concerns the question. No new paper by the authors named in the brief.
- Not opened, titles only: 2610.33905 (Grimaldi-Headrick, typical states, 24 Oct), 2611.41674 (Grimaldi, large N CFTs, 30 Nov), 2512.18726 (Chou-Lao-Yang, graphical proofs).
- GitHub, all repositories, "superbalanced" created since 14 Dec: 3 issues, all in Physics Commons and all known already (#3073, #3289, #3308; last change 19 Dec).
- Catalogue: newest commit is still 695490ac (15 Dec). Commit titles only.
- Citations of 2611.21726: one web search, nothing new. Semantic Scholar was not asked again since 14:05.

**5.** Original: A. V. Karzanov, M. V. Lomonosov, "Flow systems in undirected networks", in: Mathematical Programming (O. I. Larichev, ed.), Institute for System Studies, Moscow,
1978, pp. 59-66, in Russian. NOT SEEN; I found no copy. The entry KL in refs.bib agrees with the reference lists of Hirai [14] and Headrick-Held-Herman [24].
Other papers translate the title as "Multiflows in undirected networks" [snippet].
- Hirai, J. Oper. Res. Soc. Japan 53 (2010) 149-156, Thm 1.1 [read]: "Let A in 2^T \ {empty, T} be a set system on T. Then A is lockable if and only if A has no pairwise crossing triple. In
  addition, if lockable, then there exists an integral multiflow locking A in every inner Eulerian network (G, T, c)." Crossing: "none of A \ B, B \ A, A & B, and T \ (A | B) is empty."
  Lockable means for EVERY network, with c : E -> R+, so real weights are included.
- Headrick-Held-Herman, Thm A.1 [read]: "Let N be an inner-Eulerian network, and I a family of subsets of T without a pairwise-crossing triple. Then there exists an integral path set
  that locks I."
- The paper states the "if" half with the correct crossing condition. Three small additions:
  (a) say that the converse also holds; (b) add Frank, Karzanov, Sebo, SIAM J. Discrete Math. 10 (1997) 158-170, which Hirai and Headrick-Held-Herman cite for a proof;
  (c) real weights: Headrick-Held-Herman prove the rational case and write that for real weights "we have neither seen this statement in the literature nor proved it". Hirai's
  statement covers it. One line settles it: approximate the weights by rationals; the flows on the finitely many simple paths are bounded, so a subsequence
  converges, and minimum cuts are continuous in the weights.

# WHAT WAS DONE
5 fetches: 2008.03197 (PDF), Hirai's note (PDF, author's copy), one arXiv listing, one GitHub issue search, one catalogue commit list. 20 web searches (their summaries are machine-written;
nothing above rests on one unless marked [snippet]). Local text of ten holography papers searched for "lock", "crossing", "Karzanov": none mentions the locking theorem;
2601.19979 (He-Lee-Ooguri) has Headrick-Held-Herman in its reference list.
Repeat before release: item 4, and a look into Lomonosov 1985 for item 3.

# Follow-up, 22 December 2026, evening
- **The 31 papers that INSPIRE lists as citing arXiv 2008.03197.** The arXiv sources of all 31 were downloaded and their full text searched (a text search, not a complete
  reading) for: locking, crossing, Bell pairs near words like remove, extract, subtract and distil, superbalance, facets, trees and cycles, laminar or incomparable families, and the
  names Karzanov and Lomonosov. Every hit of the Bell, superbalance, Karzanov-Lomonosov and nesting searches was looked at. None states Theorem A, W or E, or the sharpness examples. The locking theorem appears in
  several as a tool for bit threads (for example 2105.09176 and 2205.01140).
- **Papers citing arXiv 2611.21726** (INSPIRE): one, 2612.19239, already covered.
- **Newest arXiv papers with "holographic entropy"** (to 14 December 2026), the catalogue (newest commit still 695490ac, 15 December) and Physics Commons (newest matching issue 19 December): nothing on
  six-party superbalance and nothing like Theorems A or W.
- **Lomonosov 1985: still not consulted.** Crossref, OpenAlex, two web searches and the publisher's page gave no copy we could open. The paper says so.
