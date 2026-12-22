# Reading of the printed proof of Theorem 3 (label thm:two) and of the wording of the paper

Date: 22 December 2026, 18:26. File read: `paper/main.tex`, 756 lines, sha256 begins `4e2aab773383408d`. Line numbers refer to that version.
This is an internal check made inside the project. It is not outside review.

## Part 1. Verdict: the printed proof is correct and complete, given the locking theorem

No step fails. No repair is needed for correctness. Two small changes of wording are recommended (1.8).

### 1.1 The locking theorem as quoted (lines 358-365)
- Hirai, Theorem 1.1: a system of nonempty proper subsets of the terminal set is lockable if and only if it has no pairwise crossing triple. "Lockable" there is for every
  network with capacities in the nonnegative reals. The definition of "crossing" is the one in the paper. The quotation is accurate.
- Headrick, Held and Herman, Theorem A.1, is narrower: inner-Eulerian integral networks. Their Corollary A.3 is the rational version. For real capacities they write that they have
  "neither seen this statement in the literature nor proved it". So line 362 should cite Corollary A.3 as well, and the limit argument in line 365 is useful, not decoration.
- The limit argument is right. A multiflow is a vector indexed by the finitely many simple paths between parties. Each path has an edge, because its ends differ, so its value is at most a
  weight, and the vectors are bounded. In the limit the load of each edge is at most c. For each R in the family the locked value is a finite sum of path values, so it converges, and the
  minimum cut is continuous. The condition c_n = 0 where c = 0 is harmless.
- Making paths simple keeps all end points, so it keeps all locked values.
- A path may pass through a third party. This does no harm: only end points and edge loads are used later.
- Lines 359-360 are right: crossing is invariant under complement; one-element sets cross nothing; AZ and AZ' cross exactly if Z and Z' are incomparable.

### 1.2 Lemma lem:small (lines 152-157) and Lemma lem:wedge (lines 139-150)
- Both cuts used in the first part of lem:wedge are cuts for the right regions, because K contains no party of T and a Y-cut contains neither A nor B.
- For lem:small: K without M is an AB-cut strictly inside the smallest one, so its weight is strictly larger, and the difference is exactly c(M, K\M) - w(M). Weights to the outside of K are not
  touched, so the hypothesis of lem:wedge on c'(K',{v}) holds. The condition (pull) needs only "at least", so the strict form survives small changes.
- Several minimum AB-cuts are allowed, because the smallest one is used. K = {A,B} is allowed: then there is no M, and nothing has to be checked.
- Edges of weight zero make no difference. The lemma allows changes up as well as down, and this is correct.

### 1.3 Set-up and compactness (lines 389-403)
- The set of pairs (c', xi) is closed (entropies are continuous), bounded and contains (c, 0), so a largest xi exists.
- g = 0: the only possible value is xi = 0 = g, and G' = G. The proof covers this case without a separate remark.
- Adding the empty set and T to both chains keeps two chains. A{empty} = {A}, and AT is the complement of {B}. So the entropies of A and of B drop by exactly xi, and line 397 is an identity.
- K stays a minimum AB-cut: its weight is untouched and the third condition with Y = T keeps S(AB). So the smallest minimum AB-cut K_1 of G_1 lies in K.
- The step changes weights only inside K_1, which lies in K, and only downwards. The new pair satisfies all conditions with xi + d. Subadditivity in the new graph gives xi + d <= g. So the new pair lies in the set, and this
  contradicts the choice of xi.
- The clause "only weights inside K are lowered" holds, because it is one of the conditions that define the compact set. It is not something that has to survive a limit. K is any minimum AB-cut, as the theorem says.

### 1.4 Step 1 (line 405)
Of three regions AZ two lie in one chain, and these do not cross. So there is no crossing triple. A family with one region, or with none before the empty set and T are added, is covered.

### 1.5 Step 2 (lines 407-413)
- S_1(A) = phi + a and S_1(B) = phi + b, because {A} and {B} are locked.
- K_1 contains A and B and no other party. So a path from A or B to T uses the boundary of K_1 at least once, and a path from A to B that leaves K_1 uses it at least twice. The total capacity of that boundary is S_1(AB).
- Paths between two parties of T can also use this boundary. They only help the inequality.
- Hence phi - phi_out >= g_1 > 0. The sum is finite, so some A-B path with all vertices in K_1 has a positive value. A direct edge AB is a possible path.

### 1.6 Step 3 (lines 415-421)
- c_2 >= 0: every edge of the path carries at least v, and the path is simple, so each edge is lowered once.
- Every AX-cut, not only the minimum one that was chosen, contains an edge of the path. So S_2(AX) <= S_1(AX) - d. Ties between minimum cuts play no role.
- For Z in the family the reduced multiflow is feasible for c_2 and still gives S_1(AZ) - d. So there is equality.
- lem:small gives the third part if d is small enough. The bound on d depends on G_1. This is fine, since d is used once and there is no infinite iteration.

### 1.7 The corollaries
- cor:two: correct. Naming each region by the side without B makes the regions AZ unambiguous, and A or B may be the purifier. The conditions of lem:compare are met: (a) for all X, equality for the negative AZ, equality for
  all Y. The last claim uses Dilworth's theorem for a finite family and the definition of a facet as an extreme valid inequality. Both are used correctly.
- cor:lock: correct. One-element sets can be added to the family. Regrouping gives sum of phi_pq e(b_pq). The bound phi_pq >= i_pq/2 follows from the locked one-element sets. i_pq is 2 on its own Bell vector and 0 on the others, also
  for two or three parties. (iii) follows from (ii).
- rem:lock: correct. Subtracting a multiple of i_AB can create only the negative regions {A} and {B}, so the step can be repeated.
- The formula in line 443 agrees with eq. (3.30) of Cui et al., whose Section 3.1 also places the A-B threads in the homology region of AB for three regions, as line 424 says.

### 1.8 Recommended changes (not needed for correctness)
1. Line 362: cite \cite[Thm.~A.1 and Cor.~A.3]{HHH}. Line 365: "In \cite{HHH} it is proved for rational weights, and the case of real weights is left open there; \cite{Hirai} states it for real weights. The passage to real weights is short: ..."
2. Line 370: "equal to $G$ with some weights inside $K$ lowered (possibly none, for instance if $g=0$)".

### 1.9 Numerical test of the clause that is not in Lean
The clause "only weights inside K are lowered" is not formalised, so it was tested. For a given graph a linear program lowers weights inside a randomly chosen minimum AB-cut. It asks that every minimum AX-cut loses the full g,
that S(AZ) drops by no more than g for Z in two random chains, and that no S(Y) changes.
- 10,923 random graphs with 4 parties besides A, B and 4 inner vertices, 2,132 of them with more than one minimum AB-cut: feasible every time. This test alone is weak. With all regions AZ in the family it was also feasible in 4,837 of 4,837 such graphs.
- The graph G_0 of Section 8.2 and graphs made from it by changing up to four weights (8 parties), as a control where removal can fail. With all regions in the family, G_0 itself allows nothing (largest extraction 0), and the full amount came out
  in only 27 of 52 graphs. With two random chains the full amount came out in 104 of 104. With three random chains it came out in 52 of 52, which says nothing about three chains in general.
This is floating-point evidence and no part of the proof.

## Part 2. Wording

### 2.1 Must be changed before release
| Line | Now | Suggested |
|---|---|---|
| 2-9 | Source comments: "Nothing here is to be sent, posted ...", "REFEREE STATUS", "accepted as a statement in INTERNAL_CHECK_E.md", "a fresh referee for the printed proof" | Delete all eight lines. Whoever gets the source reads them, and "accepted" and "referee" suggest a journal |
| 33, 60 | Red note on the status of the six-party question | Delete. The sentence before it, "remains open here", is enough |
| 36, 37 | Author placeholder; "Internal draft, 22 December 2026" | Author's name; plain date |
| 538, 703, 707, 714, 736 | Red notes to the owner | Fill or delete; for 714 see the next row |
| 714 | The survey of Lomonosov (1985) was not opened | Keep the fact in plain words: "We could not consult the survey of Lomonosov, Discrete Appl. Math. 11 (1985), 1--93, and have not compared our results with it." |
| 733 | Placeholder on AI tools | "AI tools were used as assistance in this work, for the proofs, the programs, the literature search and the text. The author is responsible for the content. Nobody outside the project has checked this paper." The owner decides the wording. It should not say less than the placeholder does |

### 2.2 Statements stronger than what is shown
| Line | Problem | Suggested |
|---|---|---|
| 703 | "replayed with the separate kernel checker leanchecker". leanchecker comes with Lean and replays the compiled files through Lean's own kernel. It is not a second implementation | "built again from the sources on a second machine, and the compiled files were replayed through Lean's kernel with \texttt{leanchecker}, without error. This is not an independent implementation of the kernel." |
| 723 | "one linear program ... which decides realisability of a given vector for graphs of every size". The paper proves only one direction (Proposition prop:cert). The other direction is true but not shown | Add: "Conversely, if there is no certificate, Farkas' lemma gives weights on the pairs in $\Lab(S)$ for which every cut is large enough and the cuts $\{x_J=1\}$ have weight at most $S(J)$; this graph realises $S$. The program has one condition for every set of labels." Or weaken "decides" to "can prove non-realisability" |
| 45 | "pairwise not nested" depends on which side names a region. A pair such as AX, BY is never nested as written, although AX and the complement of BY may be | "Three of its negative terms separate $A$ from $B$ and, named by the side of $A$, are pairwise not nested" |
| 72 | Same point: "covered by two chains under inclusion" appears before the naming is fixed | "... that separate $A$ from $B$, each named by its side containing $A$, are covered by two chains under inclusion" |
| 44 | "for every minimum cut" | "for every minimum cut of $AB$" |
| 48 | "Any valid inequality passes ...": the light-cone test in the literature is defined for superbalanced inequalities. For others it is this paper's extension | "The same condition can be asked of any inequality; a valid one satisfies it for a central region $c$ and a purifier $o$ if ..." |
| 609 | "We show that ... the test is the evaluation ...", while line 729 makes no claim of novelty for this | "We write out a short proof that ..." |
| 644 | "Passing forces only e(b_co)=0 and ...": passing also forces F <= 0 | "On the Bell coefficients passing forces only ..." |
| 678 | "so the test cannot tell the static cone from the time-dependent one" can be quoted alone as unconditional | "so, under these assumptions, this first-order test gives no evidence of a difference between the static and the time-dependent cone" |
| 712 | "The nearest results are ..." | "The nearest results that we know are ..." |

### 2.3 Checked and in order
- The conditional proposition in Section 9 is labelled in its title, in the sentence before it and in the text after it. (A1) to (A3) are called assumptions, and line 669 says that joint validity of (A1) and (A2) is assumed. The proof uses no more than that.
- Lemmas lem:star and lem:release and Theorems thm:startest and thm:nonsb were followed line by line. They are correct as printed.
- Corollary cor:shape, Proposition prop:data, Proposition prop:cert, Proposition prop:dual and Corollary cor:quant: proofs followed, no gap found.
- The Lean table: all names exist in the 26 files, and none of the files contains "sorry" or "native_decide". The statements of theoremA, at_least_four, theoremW, theoremW_bell, corollaryW, theoremE_graph, theoremE and three_incomparable_separating agree with the
  paper. The one weaker entry (Theorem thm:two without the clause on lowered weights) is marked as such in the table and in line 701.
- The open status of six parties is stated plainly in lines 49, 60, 74, 458 and 520.
- The printed text (without the source comments) nowhere says "refereed", "reviewed" or "accepted". "Separate program" is used only for computations.
- "We did not find ... in print" (708-718) is worded with care, and its limits (titles only for 31 papers) are stated.

### 2.4 Outside main.tex, if the folder becomes public
- `README.md` was being edited while this was read. At 18:25 its line on `lean/` (line 48) and the line after the commands (line 63) still said "independent rebuild and kernel replay". Suggested: "rebuild on a second machine and replay through Lean's kernel".
- File names such as `paper/INTERNAL_CHECK_PAPER_1.md` and `notes/INTERNAL_CHECK_*.md` read like journal reviews. Say once in the README that they are internal checks written inside the project and that there was no outside review, or rename them.

## What was not done
The proofs of Theorems thm:three and thm:cycle were read but not checked at the same depth, since they are formalised. The computations of Sections 6 and 8 were not run again. The original paper of Karzanov and Lomonosov (in Russian) was not
opened; the theorem was compared with the two English sources above.
