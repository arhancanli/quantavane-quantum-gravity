# QG1 lane 4: more than two separated negative regions   (Tue 22 Dec 2026, 14:29 to 15:16)

Labels: PROVED (full proof here, NOT yet refereed) / HAND (sketch) / NUMERICAL (LP or sampled) / EXACT (integers, re-run by a second program). No odds.
Only inequalities with NO non-separated negative region are treated here (n = 0).

## 0. Answer in four lines
1. PROVED, any t: **Theorem D.** If the separated negative regions can be covered by TWO CHAINS, the Bell part can be subtracted. Contains Theorem C, and Theorem L when n = 0.
2. EXACT: this is where it stops. With THREE pairwise incomparable negatives it is false: 6 positive separated regions, 10 terminals. With four: 4 positive, 8 terminals.
   So "the Bell part can always be subtracted, for every t" is true for N <= 2 negatives and false for every N >= 3.
3. By Dilworth, for t = 5 and n = 0 a bad inequality needs three pairwise incomparable separated negatives (and four separated positives, Theorem A).
4. CLAIM(5) is still OPEN. Five does not enter in 1, and 2 lives at t = 8 and t = 10. The missing step is in section 5.
These examples do not contradict lane 2's "7 or 8 negatives": that count is at t = 6. Fewer negatives need more terminals.

## 1. Intuition
Three numbers matter at each cube label x: how much the fractional cuts p_k may be raised, how much they may be lowered, and which pairs x < y are in the wrong order
(p_k(x) > p_k(y), a "reverse pair"). Each label can serve one unit up and one unit down. Draw the reverse pairs as edges, coloured by k. If a component has at most
one cycle, each edge can be given its own vertex and everything is served. Trouble needs two cycles. With two colours a cycle alternates 1,2,1,2 and p_1 would strictly
decrease all the way round, so there is no cycle at all. Two chains behave like two colours. Three free colours allow cycles, but only long ones (8 and up).

## 2. The finite problem
Data: b_k >= 0, z_i >= 0, p_k: {0,1}^m -> [0,b_k], p_k(0) = 0, p_k(1) = b_k, with (H) sum_k |p_k(x)-p_k(x')| <= z_i for neighbours in direction i.
z(x) = sum of z_i over x_i = 1, beta = z(1) - sum b_k, and a(x) = z(x) - sum_k p_k(x). Then 0 <= a <= beta, a is increasing, and for x < y
   a(y) - a(x) >= 2 sum_k (p_k(x)-p_k(y))^+ .      (one line from (H))
**Lemma 1 (PROVED).** (G) of section 2C has a solution iff there are increasing psi_k with psi_k(0) = 0, psi_k(1) = b_k, t = z - sum psi_k increasing, and at every label
   (R)  2 sum_k (psi_k-p_k)^+ <= a(x)   and   2 sum_k (p_k-psi_k)^+ <= beta - a(x).
Proof. Write e = sum |psi_k-p_k|. (R) says e <= t and e <= beta - t: insert t = a - sum(psi_k-p_k). If (G) holds, then t = p+q, p-q >= e, 0 <= q, p <= beta/2 give both. If both
hold, L = (t+e)/2 and p = the least increasing function >= L with q = t - p increasing (the maximum over cube PATHS of 2C, Step 4). QED [Corrected 15:4x: the closed
formula max over y of L(y) - t(y) + t(x and y), printed here first, can make q fail to be increasing; found while writing the paper, Lemma 10 there.]
So (R) solvable for all data with N functions => the Bell part can be subtracted for N negatives, every t (2C, "Why (G) finishes", does not use N = 2).

## 3. Theorem D (PROVED, not refereed)
**Theorem D.** Let e be valid, written without B, with no negative region outside {AZ : Z in F}, F a family of sets of other terminals that is a union of two chains. Then
e - (e(b_AB)/2) I(A:B) >= 0 is valid. Any number of positive regions, any t.
**Corollary.** A facet with e(b_AB) > 0 other than subadditivity, without non-separated negative regions, has three pairwise incomparable separated negative regions (Dilworth).
**Proof**, in the language of the Lean proof of Theorem C (LEAN_THMC.md): fractional cuts, no uncrossing.
*Set-up and Farkas* as there: if no new weights inside K work, there are z_i >= 0 and for every Z in F a fractional cut p_Z of the new graph (outside vertices and cube labels), of mass
b_Z: p_Z = b_Z at A and on Z, 0 at B and on the other terminals, with (H), and
   (D)  sum_Z out(p_Z) + sum z_i c(H_i) < sum_Z b_Z S(AZ) + beta g,      out = cost over the edges not inside K, beta = sum z_i - sum b_Z.
(If beta < 0 there is nothing to prove: any path from A to B has sum z_i >= sum b_Z.) To show: (D) is impossible.
*Filling.* Let Z_1 < ... < Z_r be one chain. For a number P in [0, b_1+...+b_r] put fill_j(P) = min(b_j, max(0, P - b_{j+1} - ... - b_r)): the largest set is filled first. Then
 (i) sum_j fill_j(P) = P;   (ii) each fill_j is increasing, so sum_j |fill_j(P) - fill_j(Q)| = |P - Q|;
 (iii) with P = sum_j p_{Z_j}, fill_j(P) = p_{Z_j} at A, at B and at every terminal, because a terminal lies in Z_j for all j from some index on.
 Replace p_{Z_j} by fill_j(P). By (iii) it is again a fractional cut for Z_j, and by (ii) sum_j |change along an edge| = |change of P| <= the old sum. So out does not grow, (H) stays, (D) stays.
*Two functions.* Let P_1, P_2 be the sums over the two chains (a set in both chains is put in one), with masses B_1, B_2. They satisfy (H). Steps 1 to 4 of 2C, or QGCFun in Lean, give increasing
 psi_1, psi_2, p, q on the labels with sum z, end values B_1, B_2, beta/2, beta/2, and p - q >= |psi_1-P_1| + |psi_2-P_2|.
 The only inequality used is P_1(x) + P_2(y) <= z(x or y), which holds for the GROUPED sums by (H) for the pairs (x,y), (x,0), (y,0).
*Back.* Inside K replace fill_j(P_i) by fill_j(psi_i), outside keep it. This is a fractional cut for Z_j, so by the co-area formula its cost is >= b_j S(AZ_j). Summed over F, (ii) gives
 sum_Z b_Z S(AZ) <= sum over pairs of labels c(x,y) (|d psi_1| + |d psi_2|) + out + sum_x w(x) (|psi_1-P_1| + |psi_2-P_2|)(x).
 With p as a cut for B and q as a cut for A: (beta/2)(S(A)+S(B)) <= sum c(x,y) (|dp|+|dq|) + sum_x w(x) (beta/2 - p + q)(x), and S(A)+S(B) = 2g + w(inner).
 Add: |d psi_1|+|d psi_2|+|dp|+|dq| = z-distance for comparable labels and <= it in general, so sum_Z b_Z S(AZ) + beta g <= sum z_i c(H_i) + out. This contradicts (D). QED
*What to add in Lean:* one function `fill` with (i) to (iii); the rest of QGCThm is used for P_1, P_2.
*End-to-end test (NUMERICAL, thmD.py):* on graphs where extraction fails for 4 incomparable negatives, 802 random families covered by two chains (up to 4+4 regions, 8 terminals): repairable in 802 of 802.
Control in the same program: the graph's own 4 incomparable negatives: repairable in 0 of 16. Every failing N = 3 to 4 example found in this lane has pairwise incomparable negatives, as Theorem D demands.
*Answer to the coordinator's question (22 Dec, Lean message).* p_i(x) + p_j(y) <= z(x or y) holds for EVERY pair, for any N, and is not enough: section 4. What makes Theorems L and C work is that the
negatives fall into at most two chains, and then the grouped inequality is the right replacement. For three incomparable negatives no replacement exists, since the conclusion is false.

## 4. Three incomparable negatives: exact counterexamples
General form. Data p (integers, (H)), terminals tau at labels x_tau with sigma_tau in {0,1}^N, X_i = {tau : x_tau has coordinate i}, Z_k = {tau : sigma_tau,k = 1}. Then
   e = sum z_i S(AX_i) + sum_tau d_tau S(tau) - sum_k b_k S(AZ_k) >= 0,    d_tau = sum_k |p_k(x_tau) - sigma_tau,k b_k|
is valid (PROVED): in any graph give each vertex its label from the min cuts of the AX_i. The sets {p_k > s}, 0 <= s < b_k, are cuts with A inside and B outside; where a terminal is on the wrong side add or remove
the min cut of tau, at cost S(tau). Integrate over s and use (H). Also e(b_AB) = sum z_i - sum b_k = beta.
**Example N = 4 (EXACT), m = 4, t = 8** (cert_4_333_0.json). Terminals 0..7.
 X_1..X_4 = 123, 145, 0246, 167 with z = 4, 3, 3, 4.   Z_1..Z_4 = 0467, 1356, 0237, 0245 with b = 2, 5, 3, 2.   Coefficients of S(tau): 4,4,0,4,0,4,4,1.   e(b_AB) = 2.
 p_1 = 0001102221112222, p_2 = 0111000102152225, p_3 = 0302130322221323, p_4 = 0021122201110222 (values at labels 0000, 0001, ..., 1111).
 Graph on the 4-cube, A = 1111, B = 0000, each terminal joined with weight 1 to the label 0=0100 1=1011 2=0101 3=0001 4=0110 5=0010 6=1100 7=1000. Edges of weight 1:
 0000-0001 0000-0010 0000-1000 0001-0011 0001-0101 0010-0011 0010-0110 0011-0111 0011-1011 0100-0101 0100-0110 0100-1100 0101-0111 0110-0111 1000-1001 1000-1100 1001-1011 1011-1111
 1100-1101 1101-1111; weight 2: 0000-0100; weight 3: 0111-1111.   Here I(A:B) = 2 and e(S) = 0, so e - (e(b_AB)/2) I(A:B) = -2 < 0.
**Example N = 3 (EXACT), m = 6, t = 10** (cert_3_355_0.json). Terminals 0..9.
 X_i = 234, 0145, 02346, 678, 4589, 0126789 with z = 3,5,3,2,3,4.   Z_k = 23567, 14789, 01359 with b = 4,9,5.   Coefficients of S(tau): 5,5,4,3,7,5,5,7,2,7.   e(b_AB) = 2.
 The graph (41 cube edges of weight 1 or 2, ten pendant edges of weight 1) and p are in the file. I(A:B) = 2, e(S) = 0, so again -2 < 0.
In both, all X_i are distinct, no X_i equals a Z_k, and the Z_k are pairwise incomparable. Isolated terminals can be added, so N = 3 fails for every t >= 10 and N = 4 for every t >= 8.
Programs: g3.py, cg2.py, cg3.py, cert.py find them by LP; verify4.py checks them in integers with its own max-flow and no LP (16 certificates, 16 violations). valid.py: e >= 0 on 150 random graphs each
(weak: the minimum there was 36 and 162). All seven published facets of Ju-Czech have 12 to 15 separated negatives; these e are valid but NOT claimed to be facets.
**How they were found (NUMERICAL).** Reverse pairs forming a theta graph (two vertices joined by three paths). Vertices = labels, each serving one unit; one more edge than vertices.
| path lengths | labels | N = 3 | N = 4 |
|---|---|---|---|
| 2,2,2 | 5 | - | impossible on every cube, all 11 colourings (N = 6: all 18) |
| 1,3,3 | 6 | - | impossible, all 33 (N = 6: all 77) |
| 2,2,4 | 7 | - | impossible, all 95 (N = 6: 43 of 48 tried, 5 undecided, 294 not tried) |
| 3,3,3 | 8 | impossible, all 16 | FAILS already on the 4-cube |
| 2,4,4 / 1,5,5 / 3,3,5 | 9 / 10 / 10 | impossible, all 30 / 60 of 61 (61 of 61 in a second program) / 59 of 60 | not run to the end |
| 3,5,5 | 12 (two carry no weight, so t = 10) | FAILS on a 6-cube | - |
"Impossible" = the LP over all types of coordinates at once, with extra cube vertices as cuts, has value 0; so it covers every m, but in floating point, and only this dual shape. For N = 3 no 6-cycle of
reverse pairs with full budgets exists (11 of 11 colourings), 8-cycles do. The first search (climb3.py) hit 1 of 109 theta starts and 0 of 113 random starts at N = 4, so its zeros at N = 3 meant nothing, and N = 3 does fail.

## 5. Terminals: which extra inequalities, and where five would have to enter
**(T) (PROVED, same proof as Lemma 1).** If all edges leaving K at label x go to one terminal tau, (R) is needed only with the signs of tau:
   2 sum over k with tau not in Z_k of (psi_k-p_k)(x) <= a(x),    2 sum over k with tau in Z_k of (p_k-psi_k)(x) <= beta - a(x).   (signed sums, no positive parts)
In the proof take L = max(0, (t+e)/2) at such labels, with e the signed sum, and L = t/2 at the top label. Only this direction (the two inequalities suffice) is used.
Labels without an edge leaving K need nothing. So with every boundary vertex a terminal and t terminals, at most t labels carry a condition.
**Lemma 2 (PROVED).** Let L, R be disjoint sets of labels and suppose the only reverse pairs that must be repaired are x < y, x in L, y in R. If |L| + |R| <= 5 they can all be repaired within (R).
Proof. For a reverse pair r = sum_k (p_k(x)-p_k(y))^+ <= (a(y)-a(x))/2, so r fits both into the budget (beta-a(x))/2 of x and into a(y)/2 of y. If each component of the graph of pairs has at most one cycle, give
each pair its own vertex. A bipartite graph on at most 5 vertices with a component with two cycles is K_{2,3}. Then there is a cube label j with x <= j <= y for all x in L, y in R (the union of L). Lower each x to
min(p(x),p(j)), raise each y to max(p(y),p(j)): the cost is <= (a(j)-a(x))/2 at x and <= (a(y)-a(j))/2 at y. QED
With SIX labels the graph can have two cycles without such a j. This is the first statement in this lane that is true for 5 and not available for 6. It is NOT CLAIM(5), because it leaves out
 (a) that t = z - sum psi_k must be increasing as well and that psi must extend to the whole cube; (b) labels that are both a lower and an upper end; (c) ordinary (non-terminal) boundary vertices.
**Do the terminals rule out the violating data? For t >= 8 (N = 4) and t >= 10 (N = 3): no, section 4. For t = 5: not decided.** For an ordinary outer vertex v the condition is
   sum_k ( |psi_k(x) - r_k| - |p_k(x) - r_k| ) <= min(t, beta-t)(x),   r_k = p_k(v),
 and the worst r gives (R) back. What five terminals add (HAND): r is itself a label value, so for each of the five terminals sum_k |p_k(x) - sigma_tau,k b_k| <= z-distance(x, x_tau) when S(tau) does not
 occur in e; A and B give a <= beta and a >= 0 in the same way. Five more slacks of the same kind; whether they exclude two cycles is the open question.
Lowering the number of terminals from the examples (drop2.py: 58 runs at N = 4, 5, 7 from t = 8; 3 runs at N = 3 from t = 10): never below 8 and 10. NOT VALIDATED (the program has not been shown to remove a removable
terminal), so this counts for nothing.

## 6. Precise missing step, and next attacks
Missing for n = 0, t = 5: three pairwise incomparable separated negatives and five terminals. Theorem D is the end of the t-free road there: any proof from here on must use t = 5.
1. Prove Lemma 2 with (a) and (b): at most five labels carrying condition (T), any N. That would settle t = 5 when every boundary vertex of K is a terminal. First test: all posets of five labels by the type LP with the
   multipliers of t included (cg2.py has the machinery; the control is the six K4 labels).
2. Then (c): use the five slacks above for ordinary vertices.
3. Non-separated negatives with two chains (n > 0): Theorem L allows them for one chain, Theorem D does not for two. Step 1 of 2C fails there, but the example in 2C has a repair.
4. Lean: Theorem D from Theorem C by `fill`.

## 7. Run notes
All jobs were short (at most 9 s of CPU) and single. The governor paused three early runs (14:32, 14:37, 14:42, load 49). I stopped those three (my own), made the jobs smaller, and from 14:45 started one only while the load
was under 46 (gate.sh). cg3.py on the shape 4,4,4 at N = 3 gave no output three times; cause unknown, no verdict. No jobs running. Files: hec6/lane4/.
