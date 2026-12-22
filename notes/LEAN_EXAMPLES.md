# Lean: the two examples of Section 6 (sec:sharp)

Started 2026-12-22 19:17. Source: ~/quantavane-quantum-gravity/paper/main.tex, prop:data and the two examples; data
paper/anc/example_four.json, example_three.json. Lean 4.35.0, imports QGCGraph and QGThmA (unchanged).

## Files (compile in this order, ./check.sh File)
- QGSharp.lean: data_ineq, the inequality of prop:data for arbitrary labels and regions. Proof as in the paper, with one change:
  instead of adding and removing the cuts of single parties level by level, one function f_k = clamp(p_k(label) + sum of
  +-(...) * indicator of the minimum cut of {q}) is used, then QGC.coarea.
- QGSharpData.lean: ineq (coefficients on Finset P), prop_data (valid, value on the Bell pair), ineq_B, ineq_neg (negative regions).
- QGSharpNet.lean: graph from a list of edges; S_le_cut (cut = bits of a number), flow_le_S (flow = one integer per edge).
- QGSharpFin.lean: the same for data in Nat, so that every hypothesis is closed by decide +kernel (no native_decide).
- QGSharpFour.lean, QGSharpThree.lean: the examples; final theorems four_incomparable, three_incomparable.
- QGSharpFourPrinted.lean, QGSharpThreePrinted.lean: the inequality written out as printed (reader's check, not needed for the rest).

## Reading of the statement
- Parties are Fin 10 (Fin 12): T = 0..7 (0..9), then A, then the purifier B. The paper counts nine (eleven) parties without B.
- e R = 0 whenever B is in R, so each region is named by the side without B; for a region that separates A and B this is the side of A.
- 0 <= z, 0 <= b are not hypotheses of prop_data: they follow from the others.

## Generators (python3 -I): gen.py (cuts and flows by augmenting paths), genlean.py, genprinted.py. Only certificates; Lean checks them.
gen.py found the values of the paper: both sides 108 (S(A), S(B), S(AB) = 5, 5, 8) and 198 (6, 6, 10).

## State 2026-12-22 20:18
- COMPILED, 0 errors, axioms [propext, Classical.choice, Quot.sound]: QGSharp, QGSharpNet, QGSharpData, QGSharpFin, QGSharpFour.
  Example four is done: QGS.Four.four_incomparable. Also in that file: e_bell (= 2), e_G (= 0), G_I (= 2), S_A, S_B, S_AB (5, 5, 8),
  e_strict (value -2). Not yet replayed with leanchecker and not refereed.
- NOT COMPILED: QGSharpThree.lean (written, same proof text with the data of example_three.json), QGSharpFourPrinted.lean and
  QGSharpThreePrinted.lean (written; the first was stopped by me after about 4 minutes, without a result).
- Data compared by eye with the printed example four (X, Z, z, b, d, labels, p, 22 cube edges): the same. No mismatch.
- Next: ./check.sh QGSharpThree, then ./check.sh QGSharpFourPrinted QGSharpThreePrinted.
- Times are mostly swap: QGSharpFour took 825 s; after 690 s it had used 37 s of processor time (the end was not measured).
- check.sh: the slot test matches only real Lean processes (coordinator, 22 Dec).

SHA-256
42b15eb11799b96f6451d98a6e527b9e95aa9e4353e7bc73ff53ffbd2f1617e8  QGSharp.lean
bc913749c2dd5a6b54acf08f8daf620b29ebb548d0aa04caeeaae287c3a45298  QGSharpNet.lean
8fd45a72e16918002185f899b5c12203ce2508276ad511571b68290829d70f15  QGSharpData.lean
73e746d3666568f90d6e8bf32b02057ea7013147ef9afc0c4295c9a696646ebc  QGSharpFin.lean
e1d0f605e70b793b6e4a64604675b52e85992c4cb2a6190f791630d1b66eed40  QGSharpFour.lean
79d6b0097068082b6a5bfc847cb8d03609afabf0e07213b6fb0271f46873b1dc  QGSharpThree.lean

Update 22 December 2026, 20:50: all eight files (both examples and the printed forms) compile on a second machine with standard axioms only and passed the replay (`lean/kaggle_replay/out/qv-qg-leanfarm-2212.log`).
