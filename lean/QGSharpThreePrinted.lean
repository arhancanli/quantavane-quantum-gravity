import QGSharpThree

/-! # The inequality of the example, written out -/

namespace QGS.Three
open Finset QG

theorem others_eq : others (10 : Fin 12) 11 = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide +kernel

/-- The printed inequality holds for every graph. -/
theorem printed (N : Network (Fin 12)) :
    4 * N.S {10, 2, 3, 5, 6, 7} + 9 * N.S {10, 1, 4, 7, 8, 9}
        + 5 * N.S {10, 0, 1, 3, 5, 9} ≤
      3 * N.S {10, 2, 3, 4} + 5 * N.S {10, 0, 1, 4, 5} + 3 * N.S {10, 0, 2, 3, 4, 6}
        + 2 * N.S {10, 6, 7, 8} + 3 * N.S {10, 4, 5, 8, 9}
        + 4 * N.S {10, 0, 1, 2, 6, 7, 8, 9} + 5 * N.S {0} + 5 * N.S {1} + 4 * N.S {2}
        + 3 * N.S {3} + 7 * N.S {4} + 5 * N.S {5} + 5 * N.S {6} + 7 * N.S {7} + 2 * N.S {8}
        + 7 * N.S {9} := by
  have h := e_valid N
  unfold e ineqN at h
  rw [val_ineq, others_eq] at h
  repeat rw [Finset.sum_insert (by decide +kernel)] at h
  rw [Finset.sum_singleton] at h
  rw [Fin.sum_univ_six, Fin.sum_univ_three] at h
  simp [z, b, d, X, Z] at h
  linarith
end QGS.Three

#print axioms QGS.Three.printed
