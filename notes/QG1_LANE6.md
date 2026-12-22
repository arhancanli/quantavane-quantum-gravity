# QG1 lane 6: two-loop wedges with five other terminals   (Tue 22 Dec 2026, started 14:53)

Labels: PROVED = full proof here, NOT yet refereed. PROVED (computer) = finite exact integer check by two programs sharing no code, not yet refereed.
HAND = sketch. NUMERICAL = floating point or one program only. CLAIM(5) is still OPEN. No failure at five terminals was found.

## 0. Intuition
In a balanced wedge (QG1_LANE3.md section 3) I = G[K-{A,B}] has n vertices and n+1 edges, and an AX-cut pays 2*nu(I[W_X]), where W_X is the set of inner vertices whose
outer star pulls to the wrong side. Taking out g = 1 means building the same function X -> nu(I[W_X]) with n edges instead of n+1. A hidden vertex joined to P in U and Q in V does the work of the complete
bipartite graph K_{P,Q} at a net cost of only max(|P|,|Q|) edges. So almost every bipartite graph on U and V is cheap: for 4+4 vertices, with at most two hidden vertices, all 65,536 except the 96
copies of theta(3,3,3) itself. Extraction asks for a cheap graph that agrees with I on the patterns W_X that really occur. Five terminals offer 15 splits X | rest and few crossing ones,
so few patterns occur together.

## 1. Theorem R (PROVED): extraction by re-wiring K
Setting: I bipartite on U, V, unit edges, n = |V(I)|; each inner x has a unit leg to its own outer star with integer weights of odd total; o_x(X) = 1 if X holds more than half of them; K is a min cut of AB;
W_X = {u: o_u = 0} | {v: o_v = 1}. A bipartite graph D on (U,V) is *cheap* if it is a union of single edges and bicliques K_{P_j,Q_j} with this ownership rule: in the network with the single edges and, for each j, a
hidden vertex h_j with edges P_j -> h_j -> Q_j, every edge can be given to one of its ends, each inner vertex receiving at most 1 edge and h_j at most min(|P_j|,|Q_j|).
**Theorem R.** If numbers l_D >= 0 with sum 1 on cheap graphs satisfy sum l_D nu(D[W_X]) = nu(I[W_X]) for every X in T, then S - g b_AB is realisable, g = |E(I)| - n.
*Proof.* For a cheap D build G_D: keep the outer stars. If an inner x owns no edge but has one, add a parallel copy and give it to x. If x has no edge, join it to B (x in U) or to A (x in V) by weight 1. For every directed
network edge a -> b use weight 1 for ab, 1 for Aa and 1 for bB. Then lower Au by 1 for each u with an edge, vB by 1 for each v with an edge, and Ah_j, h_jB both by c_j = number of edges owned by h_j. No weight becomes negative.
(i) Regions AX. An edge a -> b with its two fields costs 1 + 2[a off A's side, b on it]. The leg of u together with -[u off] gives 0 if o_u = 1 and -1 + 2[u on] if o_u = 0; v is the mirror image; h_j contributes
-c_j. Constants add up to #edges - sum c_j + #isolated = n, since every remaining edge is owned by exactly one inner vertex. So the cost is n - |W| + 2(#backward edges + #vertices of W on the wrong side), whose minimum
is the smallest cut between W&U and W&V in the network with unit capacity at the vertices of W, that is nu(D[W]) (Menger; a hidden vertex can pass every matching of P_j to Q_j; parallel copies change nothing). Moving an outer
star off its majority side costs at least 1 and changes one unit leg, so it never helps. With const_X = cost of the stars, S_D(AX) = const_X + n - |W_X| + 2 nu(D[W_X]). For G itself the same formula has |E(I)| in place of n.
(ii) Regions X and ABX. Let M be a set of vertices of K-{A,B}, not isolated in D. The weight of the edges leaving M (to A, B and the rest of K) is 2*#(network edges touching M) - 2*sum_{h in M} c_h - |M inner|. The edges owned by M touch M, so this is
at least |M inner|, the weight of the legs of M. So moving M to the other side never helps, S_D(X) = S(X) and S_D(ABX) = S(ABX); in particular S_D(AB) = S(AB).
(iii) Regions BX are complements of A(T-X). Sum over D with weights l_D (a disjoint union of scaled graphs with terminals glued). QED
No statement here depends on the number of terminals. By (ii) all non-separating regions are covered, so the gap the referee found in H0-H2 (F5) does not arise, and every D is bipartite (F7).

## 2. Theorem P (PROVED): theta(3,3,3), any number of terminals, any odd stars
Poles p in U, q in V, paths p - v_i - u_i - q (i = 1,2,3). **If no region X has W_X = {p,q} exactly, the whole Bell part can be extracted.**
*Proof.* D = I + pq. Biclique {p,u_1} x {v_1,q} (four edges of D) through h, plus p v_2, v_2u_2, u_2q, p v_3, v_3u_3, u_3q. Ownership: h owns ph and hq; u_1: u_1h; v_1: hv_1; p: pv_2; v_2: v_2u_2; u_2: u_2q; v_3: pv_3;
u_3: v_3u_3; q: u_3q. So D is cheap. A maximum matching of D[W] that uses pq can avoid it as soon as W has another vertex: if only v_i of the pair is in W use pv_i, if only u_i use u_iq, if both
replace pq (and v_iu_i if used) by pv_i and u_iq. So nu(D[W]) = nu(I[W]) unless W = {p,q}. Use Theorem R. QED
So the only danger is a region X on which q and all u_i are "true" and p and all v_i are "false".

## 3. Q5 for theta(3,3,3) (PROVED, computer), and theta(2,4,4) down to a short list
**Theorem Q.** |T| = 5, I = theta(3,3,3), every outer star joined by unit edges to an odd set J(x) of terminals (1, 3 or 5 of them). Then S - g b_AB is realisable.
**theta(2,4,4) (the Ju-Czech shape), same setting: REDUCED, not finished.** All labellings except 42 classes are settled; 16 of the 42 are realised exactly, 26 are undecided. The governor killed batch.py
at 15:59 (242 MB, memory 75% used); it was not relaunched. To finish (skips done cases, about 20 to 110 s each, 250 MB): `cd hec6/lane6; PY batch.py 244 4 5 5 left244.txt graphs244.jsonl 2700`, then `PY check244graphs.py`.
| shape | labellings that must be checked | settled by one cheap graph D | left, up to symmetry | realised by an explicit integer graph |
|---|---|---|---|---|
| theta(3,3,3) | 774,400 (one bad region, taken as {0,1}; different labels on edges) | 774,372 (15 graphs D suffice) | 6 classes | 6 of 6 |
| theta(2,4,4) | 387,200,000 (one bad region for a first graph, taken as {0} or {0,1}) | 387,198,488 (24 graphs D suffice with the first one) | 42 classes | 16 of 42 so far, 26 undecided |
(Equal labels on an edge: that edge is never in conflict, drop it; I has one loop left, Theorem W.) For lane 3's list this replaces 694,600 linear programs by 6, and 5*10^8 classes by 42.
- First program: enum333.cpp, enum244.cpp (lists), batch.py (column generation, exact check by exact39.check). Second program: verify333.py (plain enumeration, own matching and ownership code) and
  verify244.py (SAT enumeration over all 16^9 labellings, without the reduction to a bad region). Same 42 classes in both programs: YES. (A first SAT run gave 255
  classes, because the list of graphs did not contain the first graph D, for which enum244 only lists the bad cases; with it added the count is as stated.) The second programs also recompute all regions of the realising graphs by a separate max-flow and compare with the
  FORMULA of section 1, not with a stored vector.
- Files (hec6/lane6): left333_M.txt, left244.txt (masks J of u0.. v0..), graphs333.jsonl, graphs244.jsonl (integer edges, terminals 0=A, 1=B, 2..6), u333_used.txt, used244.txt (the graphs D as bit masks).
- Re-run: `cd hec6/lane6; PY verify333.py; PY verify244.py`; lists: `./enum333 1500 out`, `./enum244 out`.

## 4. The exact place where five is used, and what fails at six
- Theorems R and P hold for any number of terminals. Five is used only in section 3: (a) the lists are short because labels live on five points; (b) each class on them has another realisation.
- The classes on the lists are NOT settled by re-wiring K. NUMERICAL: for the 6 classes of theta(3,3,3) no convex combination of the 65,440 cheap graphs works, also not after merging outer
  stars into one vertex whenever that keeps all regions X (up to 709 ways per class; with merging only the 100 best graphs D were tried). HAND: for (u: 0,1,4,3; v: 012,024,023,034) saturation forces every network of the type of section 1 to
  contain all nine edges at full capacity, cost 9 > 8. The realising graphs change the outside: they have vertices outside K that follow A (their side in the AX-cut is not their side in the X-cut), which
  no original star does. This confirms lane 3's guess that five enters through outer vertices that are not terminals, now on a finite list.
- Typical class: p = 0; u_i = 1, 2, 3; v_i = {0,i,4}; q = {0,1,2}. The three outer stars at p share the two terminals 0 and 4. In the Ju-Czech graph the two outer stars share ONE terminal. On five points at most two
  triples pairwise share one point, on six there are four. HAND: "two stars that share two terminals can be re-wired against each other" is the move that six terminals can avoid and five cannot.
- Control at six: Ju-Czech's labelling is not settled by any combination of cheap graphs (theta(2,4,4) pool of 6,472), nor with merging where 3,112 ways were listed (NUMERICAL), as it must be.
- Control for single-terminal labels (one program, exact combinations, SAT): theta(3,3,3) is always settled by three graphs D for up to 7 terminals; with 8 different terminals no combination exists. So this shape
  first resists at eight single terminals; the odd stars are what makes 5 and 6 matter.
- t = 4, theta(3,3,3), all 12 self-dual labels: three graphs D settle everything (one program, SAT). CLAIM(4) for this shape needs no outer move. That is the difference between 4 and 5.
- One weighted example outside Theorem Q (stars 12231 12312 11113 10121 13221 01011 11131 21011, t = 5), also not settled inside K, is realisable: exact graph, 69 edges, exact39.check.

## 5. The precise missing steps
0. The 26 undecided classes of theta(2,4,4) (section 3). A "not" there would be a candidate counterexample and needs make_cert.py and verify_hard.py.
1. **Path length.** Other two-loop shapes (longer thetas, two cycles sharing a vertex or joined by a path) are not done. Tool: for three consecutive edges a-b-c-d of I with a, d not adjacent, D = I + ad has cost |E(I)| - 1 (it is lane 3's H2), so
   extraction works unless some X leaves a and d both exposed by a maximum matching of I[W_X]. Every such triple of a long path needs its own blocking region. Wanted: with 5 terminals (15 splits, 16 labels) this bounds the length, or repeats and can be cut
   short. A finite automaton along the path should decide it.
2. **Labels.** The other 65 self-dual functions on five points (all are weighted stars) for the same two shapes; and outer vertices that follow A, which have no fixed label o_x at all.
3. **Weights.** From a general two-loop wedge to a balanced one with unit edges. Nothing proved. Without 1-3 the statement "two-loop wedges with five terminals" is open.
4. **A proof instead of a list.** State the re-wiring of two outer stars with two common terminals as a move, prove it, and derive the exceptional classes from it. This is what could extend to three and more loops.
S(5) = 6 was not needed and not checked; nothing here relies on it. Lane 3's unfinished run dechits.py 5 theta333 is superseded. jcctl.py was not run. No Kaggle job was packaged or pushed.

## 6. Machine notes
The governor killed cegar.py (509 MB) and lablp.py (318 MB, twice) and batch.py (242 MB, at 15:59), and paused one cand.py, which I then ended. I replaced the first two by smaller C++ programs (under 70 MB). enum333 20 s, enum244 16 s, batch.py about 20 s a case.
Trap: a yes from any float solver counts only after the two integer checks; all graphs counted here passed both.
