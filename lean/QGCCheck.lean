import QGCThm

/-! # Theorem C: counting form, and sanity checks that would fail for a vacuous statement -/

namespace QGC
open Finset QG

section
variable {P : Type} [Fintype P] [DecidableEq P]

/-- **Theorem C, counting form** (the style of `corollaryA`). `e ≥ 0` valid, written without `B`,
at most two regions with a negative coefficient, both containing `A`. -/
theorem theoremC_card (e : Finset P → ℝ) (he : Valid e) (A B : P) (hAB : A ≠ B)
    (hB : ∀ X, B ∈ X → e X = 0) (hA : ∀ X, e X < 0 → A ∈ X)
    (h2 : (univ.filter fun X : Finset P => e X < 0).card ≤ 2) (N : Network P) :
    0 ≤ val e N - val e (bell A B) / 2 * N.I A B := by
  classical
  have h : ∃ a b : Finset P, ∀ X, e X < 0 → X = a ∨ X = b := by
    have m : ∀ X, e X < 0 → X ∈ univ.filter fun X : Finset P => e X < 0 := fun X hX => by simp [hX]
    rcases Nat.lt_or_ge (univ.filter fun X : Finset P => e X < 0).card 2 with k | k
    · obtain ⟨a, ha⟩ := Finset.card_le_one_iff_subset_singleton.1 (Nat.lt_succ_iff.1 k)
      exact ⟨a, a, fun X hX => .inl (Finset.mem_singleton.1 (ha (m X hX)))⟩
    · obtain ⟨a, b, -, hab⟩ := Finset.card_eq_two.1 (le_antisymm h2 k)
      refine ⟨a, b, fun X hX => ?_⟩
      have := m X hX
      rw [hab] at this
      simpa using this
  obtain ⟨a, b, h⟩ := h
  refine theoremC e he A B hAB hB (a.erase A) (b.erase A) (fun X hX => ?_) N
  rcases h X hX with k | k
  · left; rw [← k, Finset.insert_erase (hA X hX)]
  · right; rw [← k, Finset.insert_erase (hA X hX)]

theorem S_union_le (N : Network P) (X Y : Finset P) : N.S (X ∪ Y) ≤ N.S X + N.S Y := by
  obtain ⟨U, hU, e⟩ := N.exists_S X
  obtain ⟨V, hV, f⟩ := N.exists_S Y
  have h1 : N.S (X ∪ Y) ≤ cut N.w (U ∪ V) := N.S_le fun p => by simp [hU p, hV p]
  have h2 : cut N.w (U ∪ V) ≤ cut N.w U + cut N.w V := by
    rw [cut_if, cut_if, cut_if, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have hw := N.w_nonneg u v
    by_cases a : u ∈ U <;> by_cases b : v ∈ U <;> by_cases c : u ∈ V <;> by_cases d : v ∈ V <;>
      simp [a, b, c, d, hw]
  linarith

theorem bell_I {A B : P} (hAB : A ≠ B) : (bell A B).I A B = 2 := by
  unfold Network.I
  rw [bell_S hAB, bell_S hAB, bell_S hAB]
  simp [hAB, hAB.symm]; norm_num

/-- The factor `e(Bell pair)/2` cannot be enlarged: on the Bell pair itself the conclusion with any
larger number `s` is false. -/
theorem factor_sharp (e : Finset P → ℝ) {A B : P} (hAB : A ≠ B) (s : ℝ)
    (hs : val e (bell A B) / 2 < s) : val e (bell A B) - s * (bell A B).I A B < 0 := by
  rw [bell_I hAB]; linarith
end

section sanity

/-- Coefficients of `2 S(02) + S(03) + S(04) - S(023) - S(024) ≥ 0`, parties `0..4`, `A = 0`,
`B = 1`: two negative regions, both containing `A`, value 2 on the Bell pair `01`. -/
def e₀ (X : Finset (Fin 5)) : ℝ :=
  2 * (if X = {0, 2} then 1 else 0) + (if X = {0, 3} then 1 else 0) + (if X = {0, 4} then 1 else 0)
    - (if X = {0, 2, 3} then 1 else 0) - (if X = {0, 2, 4} then 1 else 0)

theorem val_e₀ (N : Network (Fin 5)) :
    val e₀ N = 2 * N.S {0, 2} + N.S {0, 3} + N.S {0, 4} - N.S {0, 2, 3} - N.S {0, 2, 4} := by
  simp only [QG.val, e₀, mul_assoc, sub_mul, add_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, ← Finset.mul_sum, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

theorem e₀_valid : Valid e₀ := fun N => by
  have h1 := S_union_le N {0, 2} {0, 3}
  have h2 := S_union_le N {0, 2} {0, 4}
  have i1 : ({0, 2} ∪ {0, 3} : Finset (Fin 5)) = {0, 2, 3} := by decide
  have i2 : ({0, 2} ∪ {0, 4} : Finset (Fin 5)) = {0, 2, 4} := by decide
  rw [i1] at h1; rw [i2] at h2
  rw [val_e₀]; linarith

theorem e₀_bell : val e₀ (bell 0 1) = 2 := by
  rw [val_e₀]
  simp only [bell_S (show (0 : Fin 5) ≠ 1 by decide)]
  have t : ∀ X : Finset (Fin 5), 0 ∈ X → 1 ∉ X → (if ((0 : Fin 5) ∈ X ↔ (1 : Fin 5) ∈ X) then (0 : ℝ)
      else 1) = 1 := fun X a b => by simp [a, b]
  rw [t _ (by decide) (by decide), t _ (by decide) (by decide), t _ (by decide) (by decide),
    t _ (by decide) (by decide), t _ (by decide) (by decide)]
  norm_num

/-- Theorem C applied to `e₀`: a true strengthening, `e₀ ≥ I(0:1)`, with equality on the Bell pair. -/
theorem e₀_strong (N : Network (Fin 5)) :
    N.I 0 1 ≤ 2 * N.S {0, 2} + N.S {0, 3} + N.S {0, 4} - N.S {0, 2, 3} - N.S {0, 2, 4} := by
  have z : ∀ X Y : Finset (Fin 5), 1 ∈ X → 1 ∉ Y → (if X = Y then (1 : ℝ) else 0) = 0 :=
    fun X Y a b => if_neg fun h : X = Y => b (h ▸ a)
  have h := theoremC e₀ e₀_valid 0 1 (by decide) (fun X hX => by
      unfold e₀
      rw [z X _ hX (by decide), z X _ hX (by decide), z X _ hX (by decide), z X _ hX (by decide),
        z X _ hX (by decide)]
      norm_num) {2, 3} {2, 4} (fun X hX => by
      by_contra hc
      push Not at hc
      unfold e₀ at hX
      rw [if_neg hc.1, if_neg hc.2] at hX
      have p : ∀ Y : Finset (Fin 5), (0 : ℝ) ≤ if X = Y then 1 else 0 := fun Y => by
        split_ifs <;> norm_num
      linarith [p {0, 2}, p {0, 3}, p {0, 4}]) N
  rw [e₀_bell, val_e₀] at h
  linarith

/-- The graph form on the star with three unit edges (`g = 1/2`): `S(0) = 1` becomes `1/2`. -/
example : ∃ N' : Network (Fin 3), N'.S {0} = 1 / 2 ∧ N'.S {2} ≤ 1 := by
  obtain ⟨N', h1, h2, -, h3, -⟩ := theoremC_graph star 0 1 (by decide) (fun _ : Unit => ∅) (by simp)
    ∅ ∅ (by simp) (by simp)
  have a := h1 ()
  have c := h3 {2} (by decide) (by decide)
  have e : (insert 0 ∅ : Finset (Fin 3)) = {0} := rfl
  rw [e, star_S_single, star_I] at a h2
  rw [star_S_single] at c
  exact ⟨N', le_antisymm (a.trans (by norm_num)) (le_trans (by norm_num) h2), c⟩
end sanity
end QGC

#print axioms QGC.theoremC_graph
#print axioms QGC.theoremC
#print axioms QGC.theoremC_card
#print axioms QGC.factor_sharp
#print axioms QGC.e₀_strong
