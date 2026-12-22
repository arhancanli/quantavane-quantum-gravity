# QG1 lane 5: five or more positive regions   (started Tue 22 Dec 2026, 14:29)

Labels: PROVED / HAND / NUMERICAL / exact. No odds are given. CLAIM(5) is still OPEN; nothing here refutes it.

## 0. Intuition
A failure needs more backward edges in K than vertices that can pay for them (lanes 1 to 3). More positive regions never help the repair: each one is one more upper
bound. So the largest set of regions, all 32 sets AX, is the one hardest case for t = 5, and every smaller pattern is contained in it.

## 1. Facts used by the search
- (PROVED, one line) If S - g b_AB cannot be repaired against the positive regions P, it cannot be repaired against any larger P'. The upper bounds S'(AX) <= S(AX) - g are only added.
  So a search that adds regions when the repaired graph violates them loses nothing against a fixed pattern.
- (PROVED, short; not refereed) The inside of K needs at most M(t) vertices, M = Dedekind number: M(4) = 168, M(5) = 7,581, M(6) = 7,828,354 (A and B included).
  Take U_X = the smallest min cut of AX. X in X' gives U_X in U_X' (uncrossing). So the label x(v) = {X : v in U_X} is a monotone family of subsets of T. Merge the vertices of K with equal
  labels: no min cut drops, S(AX) for all X and S(AB) stay (the cuts U_X and K survive), and S(Y) for Y in T stays because its min cut can be taken outside K. A repair of the merged graph is a repair of G.
  Consequence for computing: m regions do not cost 2^m labels. The published patterns with 8 to 10 regions have 132 to 180 labels.
- (exact, read off the seven published facets, pat7.py) Each of the seven facets contains EXACTLY ONE K4 pattern (four triples of the six terminals, any two sharing one terminal) among its 8 to 10 positive
  regions, always with coefficients 4 to 7. The other regions mostly have coefficients 1 to 3 (one of 4, 5 or 7 in five of the facets). So "8 to 10 regions" is not a different mechanism from lane 2's four.

## 2. The search (hec6/lane5/)
Engine pc.py: labels as in section 1, min cuts in C++ (mc.cpp), regions AX added on demand from all 2^t sets, lane 2's homotopy (a terminal becomes an ordinary vertex, theta from 0 to 1).
genc.py: general contraction cube, any positive regions. khunt.py: the hunt. mkrun.py builds kaggle/full/run.py (GPU session) and kaggle/tpu/run.py; mkrun_test.py builds kaggle/test/run.py.
Parts, control first in each: (a) blind starts, A = lane 2's library, B = own draws on the m-cube with m = 4 to 6, down to six terminals: hit rate, minimal number of regions, and whether any
of the 30 K4 patterns alone already fails; (b) six-terminal failures down to five, theta recorded; (c) terminals emptied in the inequalities found, to six (control) and to five;
(d) the seven published facets with one terminal emptied, Bell part removed: one flow LP each, 7 controls (the facets themselves, must be violated) and 42 five-terminal cases.

## 3. Results so far
**Six-terminal control: NOT ESTABLISHED. Hit rate 0; no blind start has reached six terminals: every removal was cut by the clock or killed. So the five-terminal numbers below are NOT evidence for CLAIM(5).**
| test | five-terminal count | control beside it |
|---|---|---|
| (d) published facets, one terminal emptied | 2 of 42 done (facet 0 without C, facet 3 without F; 7 and 8 separating positive regions): LP minimum 0, dual bound within 1e-9, so still valid (NUMERICAL) | not run: 0 of 7 |
| (c) emptied search inequalities, mostly 4 positive regions left, a few 3 | 117 tests (one seed was run twice), 0 failures (NUMERICAL) | 0 failures in 129 at six terminals, where failures exist: NOT validated, counts for nothing |
| (b) homotopy to five | a few tries, all cut by the clock | 0 hits |
FALSE ALARM, recorded so nobody repeats it: at 14:53 the code reported theta = 1 at five terminals. It was a failed LP read as lam = 0. The solver status is now checked, the min-cut values are rounded to the safe side, and the case is gone.
Any future hit must go through hec6/method/make_cert.py and verify_cert.py before it is believed.

## 4. Machine
The governor paused or killed the local runs more than ten times (14:35 to 15:16; lab 8 to 16 GB). They were not moved to a form it skips. After each kill I started smaller, shorter runs by hand in the visible form.
Local minute of the kernel done at 15:18 (67 s) and 15:20 (50 s): no crash, no hit, all removals timed out. Some LPs still take over 10 s in one simplex call (degenerate).
| kernel | pushed | state when written |
|---|---|---|
| arhancanli12/qv-qg-lane5-2212 version 1 (GPU session, CPU work only, 7 min test, OLD code) | 15:02 | queued |
| test of the CURRENT code, about 9 min: kaggle/test/ | REFUSED 15:21, "Maximum batch GPU session count of 2 reached" (version 1 holds one of the two) | push it when version 1 has finished |
| full GPU version, 5.5 h: kaggle/full/ | NOT pushed: the control must hit in the test first | |
| TPU version, 2.25 h: kaggle/tpu/ (id qv-qg-lane5-2212-tpu, TpuV5E8) | NOT pushed, same condition | |
Read: `kaggle kernels status arhancanli12/qv-qg-lane5-2212`, then `kaggle kernels output arhancanli12/qv-qg-lane5-2212 -p DIR`; the log ends with RESULT and the counts, out_*.jsonl has one line per event.
Version 1 lacks the guard against cycling LPs and parts (c), (d): a failed control there says little; the gate is the test of the current code.
Gate: "SIX control" lines show at least one six-terminal failure and errors = 0. Then `kaggle kernels push -p hec6/lane5/kaggle/full`, and the same for kaggle/tpu.
If the control does not hit in 3 minutes on 4 cores, do not read that as a result: raise the times (180,420,90) in mkrun_test.py, or replace the cutting planes in extract() by a flow LP like flowlp(), which solved in 3 to 5 s what cutting planes had not in 12 s.

## 5. Covered and not covered
Covered with a working control: nothing yet. Not covered: every pattern of five or more regions at five terminals except the two emptied facets above; removals where the sixth terminal ends up inside K; graphs with an ordinary vertex
outside K that no six-terminal start reaches.
**Next, in order**: (1) read the test, pass the gate, push the full versions; (2) finish (d), 47 LPs of seconds to minutes: it is deterministic, cheap and has its own control; (3) the count of section 0 with the 7,581 labels: a five-terminal failure
needs non-terminal vertices that pay for each other, so look for girth 6 pair graphs on monotone families of a 5-set.
STATUS 15:21: arhancanli12/qv-qg-lane5-2212 has status "KernelWorkerStatus.QUEUED"
