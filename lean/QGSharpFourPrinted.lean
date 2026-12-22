import QGSharpFour

/-! # The inequality of the example, written out -/

namespace QGS.Four
open Finset QG

theorem others_eq : others (8 : Fin 10) 9 = {0, 1, 2, 3, 4, 5, 6, 7} := by decide +kernel

/-- The printed inequality holds for every graph. -/
theorem printed (N : Network (Fin 10)) :
    2 * N.S {8, 0, 4, 6, 7} + 5 * N.S {8, 1, 3, 5, 6} + 3 * N.S {8, 0, 2, 3, 7}
        + 2 * N.S {8, 0, 2, 4, 5} ≤
      4 * N.S {8, 1, 2, 3} + 3 * N.S {8, 1, 4, 5} + 3 * N.S {8, 0, 2, 4, 6}
        + 4 * N.S {8, 1, 6, 7} + 4 * N.S {0} + 4 * N.S {1} + 4 * N.S {3} + 4 * N.S {5}
        + 4 * N.S {6} + 1 * N.S {7} := by
  have h := e_valid N
  unfold e ineqN at h
  rw [val_ineq, others_eq] at h
  repeat rw [Finset.sum_insert (by decide +kernel)] at h
  rw [Finset.sum_singleton] at h
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at h
  simp [z, b, d, X, Z] at h
  linarith
end QGS.Four

#print axioms QGS.Four.printed
