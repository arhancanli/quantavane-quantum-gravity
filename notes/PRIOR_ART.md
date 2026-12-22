# Prior art and tools (Tue 22 Dec 2026, 13:40 - 14:05)
Labels: PROVED / HAND / NUMERICAL as in LANE_RULES. [read] = I read the statement in the paper. [abstract], [snippet] = only that much was seen.
t = number of terminals besides A and B (t = 5 is CLAIM(5), t = 6 is false). Total terminals = t + 2.

# THE THREE MOST USEFUL TOOLS (proof lanes: read this part only)

## Tool 1. The locking theorem, and what it gives at once
**Theorem (Karzanov-Lomonosov 1978)** [read, as Thm 1.1 of Hirai, "A note on multiflow locking theorem", 2010; also Thm 2 of
Ibaraki-Karzanov-Nagamochi, publication 96-98 on karzanov.net]. X, Y cross if X-Y, Y-X, X&Y and the complement of X|Y are all nonempty. A family F of
terminal sets has, in EVERY network, one multiflow that is a maximum (X, complement) flow for all X in F at once, if and only if F has no three
pairwise crossing members.
**Theorem L (ours; PROVED below, NOT refereed). Any t.** Let e >= 0 be valid, written without B (purify), and let its NEGATIVE regions that separate
A from B be AZ_1, ..., AZ_m. If the Z_j form a chain under inclusion, then e - (e(b_AB)/2) I(A:B) >= 0 is valid. The positive regions and the
non-separating negative regions are arbitrary.
So a facet with e(b_AB) > 0 other than subadditivity needs BOTH at least 4 positive separating regions (Theorem A) AND two incomparable negative ones AZ, AZ'.
Proof. F = {A}, {B}, AB, AZ_j. Singletons cross nothing, AZ_i and AZ_j are nested, so there is no pairwise crossing triple. Take a multiflow f locking F.
Then f_AB = (S(A)+S(B)-S(AB))/2 = g. K = a min cut of AB. f locks AB, so A-B paths and T-T paths never cross dK, each path from A or B to T crosses
dK once, and dK is saturated. Let f_A(e), f_B(e) be the flow from A, from B through e in dK; f_A(e)+f_B(e) = w(e). Replace the inside of K by
edges A-e of weight f_A(e), B-e of weight f_B(e), and an edge A-B of weight g. Call the new entropies S1.
 (i) S1 <= S everywhere: a cut of G cuts every path piece it separates. (ii) S1(Y) = S(Y) for Y in T: with A, B on the other side the new inner cost
 is w(e) summed over edges whose outer end is in the cut, the same as pulling K to the AB side in G, so S1(Y) >= S(Y). Y = T gives S1(AB) = S(AB).
 (iii) S1(AZ_j) >= S(AZ_j): f still routes in the new graph with the same value across AZ_j.
Delete the A-B edge: S' = S1 - g b_AB exactly. Then e(S) >= e(S1) = e(S') + g e(b_AB) >= g e(b_AB). QED
NUMERICAL check (prior_art/locktest.py; LP for f_A plus a direct recomputation of all S1): random graphs with g > 0 and an inner vertex in K.
t = 4: 3361 of 3361 maximal chains solvable; t = 5: 4086 of 4086; 0 violations of (i)-(iii). Control: asking for ALL Z at once fails in 1799 and 2075 of them.
The seven published facets (prior_art/facets.py) have 8-10 positive and 12-15 negative separating regions, with 38-60 incomparable negative pairs each.
Sanity: strong subadditivity has e(b_AC) = 2 and no separating negative region; Theorem L turns it into monogamy.
WHERE FIVE ENTERS: nowhere. This is a t-free step like Theorem A. It closes the opposite side of the problem.
WHY IT STOPS: AB crosses every AZ_j with Z_j not empty and not T, so two incomparable Z_j already give a pairwise crossing triple. The locking theorem is
sharp there, but CLAIM(5) needs less than locking: only S' <= S-g on the positive and S' >= S-g on the negative regions.
Next to try: two incomparable negatives Z1, Z2 at t = 5. Lock the chain Z1&Z2, Z1, Z1|Z2 and pay for Z2 with the positives.

## Tool 2. Five attachments need one inner vertex; six need at least three
**Theorem (Chaudhuri-Subrahmanyam-Wagner-Zaroliagis, Computing Mimicking Networks, Algorithmica 26 (2000) 31-49)** [abstract]: the minimum size S(k) of a
network with the same external flows as any given k-terminal network is S(4) = 5, S(5) = 6 (counting terminals).
Check that agrees and gives the break (PROVED, two lines): a graph on n vertices has n(n-1)/2 weights and the cone for k terminals has dimension 2^(k-1)-1, so
n(n-1)/2 >= 2^(k-1)-1. k = 4: n >= 5. k = 5: n >= 6, exactly 15 = 15. k = 6: n >= 9, three inner vertices. k = 7: n >= 12.
USE: any piece of K or of the outside that touches the rest in at most five vertices can be replaced by ONE inner vertex plus edges.
FIVE AGAINST SIX: glue A and B into one terminal. The non-separating entropies are then a (t+1)-terminal vector: for t = 5 that is the five-party cone, which
is completely known (Hernandez-Cuenca 1903.09148); for t = 6 it is the six-party cone, which is not. HAND: this is a place where "five" is a theorem and
not a count, but it controls only the regions that do not separate A from B, and decomposing the vector does not decompose the graph.
CAUTION: read the paper before using S(5) = 6 in a proof; I saw the abstract only and did not see whether it is for undirected networks.

## Tool 3. When cut conditions are enough, and the exact point where they stop
Terminals of the demand graph H, any host graph, fractional flows.
- **Papernov 1976; Karzanov 1985; short proof Schrijver, JCTB 53 (1991) 32-39, Cor. 1-3** [read Schrijver]: the cut condition suffices for every host graph
  if H (no isolated vertices) is K4, C5 or a union of two stars. For every other H it fails for some host [Karzanov 1990, after (1.2), read].
- **Karzanov, Sums of cuts and bipartite metrics (1990), Thm 1 and (3.1)** [read]: if H has 5 vertices, or is a triangle plus a star, then cuts together
  with metrics induced by K_{2,3} suffice.
- **Same paper, section 3** [read]: if H contains three disjoint edges, NO finite list of metrics suffices. Two disjoint triangles: a finite list.
USE: the star replacement of K has H = union of two stars, which is why STATE_QG1's reduction is exact. If one inner vertex v is kept, H is a union of
three stars (A, B, v). With at most two boundary classes H has 5 vertices, so routability is decided by cuts and K_{2,3} metrics. With three boundary classes it
contains three disjoint edges.
SO: a proof that keeps an inner vertex and wants a min-max formula for routing cannot come from general multiflow theory beyond two boundary classes. It must
use the freedom to choose the weights. This break is at 3 boundary classes, NOT at t = 5 against 6; the resemblance to "5 points hold 2 disjoint pairs, 6
hold 3" is suggestive only.

# A. PRIOR ART
| item | verdict |
|---|---|
| 1. CLAIM(5) | NOT FOUND. Open in everything I could search up to 22 Dec 2026 |
| 2. Theorem A | NOT FOUND. Nearest: the locking theorem and Ju-Czech's tree theorem |
| 3. Labels and one linear program | Labels KNOWN, saturation rule KNOWN (public code), LP set-up PARTLY KNOWN, the combination NOT FOUND |
| 4. Light-cone test, non-superbalanced | PARTLY KNOWN: 2601.09989 needs only balance |
| 5. QG3_LANE1 section 3 | Thm 1 forward: KNOWN or ANNOUNCED; star proof idea partly public; converse and Thm 2 NOT FOUND; Lemma 2 essentially KNOWN |

**1. CLAIM(5).**
- 2611.21726 is still v1 on arXiv. Semantic Scholar lists two citing works: 2612.19239 and Dayawansa's facet family (Zenodo 25173488, facets superbalanced by
  construction). Neither treats six-party superbalance.
- The claim for all N was "proved" in He-Hubeny-Rangamani 2002.04558, Cor. 2 [read]: "All non-redundant HEIs that are not SA are superbalanced." Ju-Czech refute
  its Theorem 1 at N = 7. 2601.09987v2 (Oct 2026) still repeats it. No repaired N = 6 version found.
- Physics Commons, issue #3073 (18 Dec 2026, Zhang-Cui): all 88,160 catalogued six-party facets other than S_A+S_B-S_AB are superbalanced, by exact check. So
  OUR SCAN OF THE FACETS IS NOT NEW. The catalogue README says its six-party lists are partial. Issues #3289 and #3308 assume superbalance.
- Catalogue at 695490ac (15 Dec, newest): README, 4 docs, commits, 100 newest issues: no statement about superbalance or Bell pairs.
  Its module _graph_epr.py treats only targets with every pair mutual information zero, so rays found that way could never have been counterexamples. I did
  not find out how many rays came from it. Add this to the caution on the 3.8 million rays.
**2. Theorem A.** No statement found of the form "three separating positive regions are not enough" or "four are needed". Ju-Czech have: extraction on every tree
  graph (Supplement A) and the link between facets and rays (L1, L2). Chen-Tan 2310.11367 Thm 1 [read]: if the negative family is laminar and the positive side
  separates every pair at least as much, the inequality is valid. That sits next to Theorem L, not Theorem A. Theorem L itself: NOT FOUND, but it is a short
  corollary of the locking theorem; say so wherever it is used.
**3. The method.**
- Monotone labels, disjoint regions exclude each other, merging, and the number 1,422,564: Avis-Hernandez-Cuenca 2102.07535, Thm 1(b)(c), eqs. 2.11-2.13 [read]. Merging
  and a Dedekind-number bound: Khan-Raghavendra-Tetali-Vegh 1207.6371, Thm 3.1 [read].
- The rule for saturated submodularity: catalogue code _graph_cut_domains.py, first commit 17 Oct 2026 [read]: "the union of two minimal cuts is a minimum cut
  for the union." Used there to prune searches with 4 or 5 inner vertices. _graph_reductions.py (14 Jul 2026) has the zero-edge rule.
- Deciding realisability: Avis-Hernandez-Cuenca Prop. 9 [read], a MIXED INTEGER program for a fixed number of vertices.
- NOT FOUND: all saturated labels listed at once (65 to 97 of them), subdivision of edges through labels, column generation, and one LP without integers that
  answers yes or no for every graph size. Claim only that, and credit the three sources above.
**4. Light-cone test.** GHH 2508.21823v4 assume Q superbalanced. 2612.19239, footnote 1 [read]: "Superbalanced HEIs are the ones to which the majorization test
  applies." But 2601.09989, section 1.2 [read]: "Every null reduction of every balanced holographic entropy inequality passes the majorization test", given a
  contraction map. The Ju-Czech facets have one and are balanced for each purifier other than A and B. No paper found that runs the test on them.
**5. QG3_LANE1 section 3, source by source.**
- 2508.21823v4 [read in part; v3 not seen]: the test, eq. 69 (weighted majorisation = all concave h), LCC-safe, Conjectures 1-5. Superbalanced Q only. No star
  graph and no min-cut reading of the test. Conjecture 1 (valid => passes) is left open there.
- 2601.09987v2: Thms 1-3 prove Conjecture 1 for contraction-provable superbalanced inequalities. Thm 5 [read] puts star graphs with unit legs and one leg
  of weight k-2 into a valid balanced inequality to get region dominance: validity on stars, no contraction map, but no general legs and no majorisation.
- 2601.09989v2: section 2.2, passes for BALANCED + contraction map; section 3, null reductions of superbalanced ones are valid. No star graphs.
- 2612.19239: every valid inequality has a real contraction map, and a forthcoming paper will show that this "is sufficient for an inequality to pass the
  majorization test". So Theorem 1 forward, for superbalanced Q, is ANNOUNCED. No star graphs.
- Zhang-Cui note in issue #3073 (18 Dec 2026) [read]: "Stars with a distinguished region" evaluates a valid Q on stars with two heavy legs and gets
  -sum_{J containing i} q_J (|J|-t)_+ >= 0; eq. (5) does it with one more free leg w. THIS IS IDENTITY (2) of Lemma 1 for legs 1,...,1,w, from validity alone. It has
  neither general real legs, nor majorisation, light cones or non-superbalanced Q (the words do not occur). Cite it for Lemma 1.
- 2309.06296, Prop. 3 [read]: the older star test, unit legs and one free leg.
- Ju-Czech Supplement A [read]: s(T) = s(T') + (I(A:B)/2) b_AB on every tree, T' a forest. Repeating it pair by pair is allowed, since a Bell pair on CD has I(A:B) = 0.
  That already gives what Theorem 2 needs from Lemma 2. New in Lemma 2 only: the closed formula and that the rest is again a star.
VERDICT. Lemma 1: special cases public, general form not found. Theorem 1 forward: known with a contraction map, announced without. Theorem 1 converse (a superbalanced
Q passes iff it is >= 0 on stars whose two heavy legs carry half the weight): NOT FOUND. Theorem 2: NOT FOUND.
Free strengthening (HAND): the same argument with Supplement A in place of Lemma 2 gives Q' >= 0 on every TREE graph, not only on stars.

# B. OTHER TOOLS
| result | use at t = 5 | why it stops |
|---|---|---|
| Hirai 2010, Thm 1.2 [read]: a family of partial cuts (X;Y) is lockable iff no pairwise crossing triple and no crossing pair with different unions | locks A-to-B flow with other partial cuts | (A;B) and (AZ; rest) are nested, but AB brings back the triples of Tool 1 |
| Fleiner, Combinatorica 21 (2001) 445 [read]: a 3-cross-free family on n points has at most 10n members | bounds what one multiflow can lock | linear in n, while the regions grow as 2^t |
| Mader 1978 splitting-off [snippet]: at a vertex of even degree with no bridge, edges can be paired off keeping every PAIR connectivity | clears vertices when only pairs matter | does not keep terminal cuts: a star with 4 unit legs has S = 2 on all three splittings into pairs, sum 6; pair flows total 2 and give at most 4 (PROVED here). Lovasz, Frank and Szigeti refine it; not read |
| A vertex of degree 3 can be replaced by a triangle (exact) | clears every inner vertex of degree 3 | false at degree 4, same star |
| Chen-Tan 2310.11367, Thm 1 [read]: laminar negatives | validity by pair counts alone | crossing negatives; they say the full list of inequalities is open |
| Zivny-Cohen-Jeavons 0811.1885, Thm 3.8 [read]: a submodular function of 4 binary variables is a min over hidden variables of a cut function iff it is a nonnegative sum of "fans" | Z -> S(AZ) is such a function of t variables, and subtracting g only shifts a constant; the whole difficulty is the link to the non-separating half | complete at arity 4 only, so it covers t = 4; t = 5 is already open. Does not see 5 against 6 |
| Dedekind-type bounds, 1207.6371 and Krauthgamer-Rika 1207.6246 [first read, second not] | size of a complete label set | exponential in the number of terminals |
Not found: any theorem on when a NEGATIVE edge between two terminals can be absorbed (our problem word for word), a characterisation of cut functions for
six or seven terminals outside the holography papers, or a T-join statement that fits. One web search on the first, one on the second; T-joins were not searched separately.

# C. WHAT WAS SEARCHED (22 Dec 2026)
- arXiv API, slow, newest first: "holographic entropy cone" 38 hits; "holographic entropy inequalities" 31; "contraction map" AND holographic 7; superbalance OR
  superbalanced 34 (mostly superballs). All titles read, 7 recent abstracts read. After 16 Nov: 2611.41674, 2612.15705, 2612.19239; none on this question.
- Semantic Scholar citations of 2611.21726. INSPIRE did NOT work: it ignored the citation query, so nothing rests on it.
- GitHub: catalogue tree, docs, 100 commits, 100 issues; Physics Commons by four searches (30 issues; comments of 8). Searching there for the arXiv number returned 0 although two issues cite
  it, so that search misses things. Also hec-ladder-facets, hec-facet-family, Holographic-Multi-Entropy-Cone (READMEs).
- 9 web searches. Seen but not opened: Zenodo 24941829 (contractions for balanced inequalities, five regions).
- Physics Commons lists PC-38 and PC-986 (static against time-dependent inequalities) as problems; they matter for QG3.
- Repeat on 27 Dec: 2611.21726 versions, Grimaldi et al. "to appear", Physics Commons #3073.
