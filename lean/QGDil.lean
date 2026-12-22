import QGDThm

/-! # Dilworth's theorem for width two, and "at least three pairwise incomparable negatives" -/

namespace QGD
open Finset QG QGC

section dilworth
variable {α : Type} [PartialOrder α] [DecidableEq α]

/-- `a` and `b` are incomparable. -/
def Inc (a b : α) : Prop := ¬ a ≤ b ∧ ¬ b ≤ a

theorem chain_max (t : Finset α) (ne : t.Nonempty) (h : ∀ u ∈ t, ∀ v ∈ t, u ≤ v ∨ v ≤ u) :
    ∃ x ∈ t, ∀ u ∈ t, u ≤ x := by
  obtain ⟨x, hx⟩ := t.exists_maximal ne
  exact ⟨x, hx.prop, fun u hu => (h u hu x hx.prop).elim id fun k => hx.le_of_ge hu k⟩

/-- The regrouping step: `x` is the largest element of the chain `C` that is incomparable to
something in the chain `D`, and `x ≤ a`. -/
theorem regroup (C D : Finset α) (a x : α) (hC : ∀ u ∈ C, ∀ v ∈ C, u ≤ v ∨ v ≤ u)
    (hD : ∀ u ∈ D, ∀ v ∈ D, u ≤ v ∨ v ≤ u) (hxa : x ≤ a)
    (hx : ∀ u ∈ C, ∀ v ∈ D, Inc u v → u ≤ x) :
    ∃ C₁ C₂ : Finset α, insert a (C ∪ D) = C₁ ∪ C₂ ∧ (∀ u ∈ C₁, ∀ v ∈ C₁, u ≤ v ∨ v ≤ u) ∧
      ∀ u ∈ C₂, ∀ v ∈ C₂, u ≤ v ∨ v ≤ u := by
  classical
  have cross : ∀ u ∈ C, ¬ u ≤ x → ∀ v ∈ D, u ≤ v ∨ v ≤ u := fun u hu hux v hv => by
    by_contra hc
    push Not at hc
    exact hux (hx u hu v hv ⟨hc.1, hc.2⟩)
  refine ⟨insert a (C.filter fun u => u ≤ x), D ∪ C.filter fun u => ¬ u ≤ x, ?_, ?_, ?_⟩
  · ext u
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
    by_cases k : u ≤ x <;> simp only [k, not_true_eq_false, not_false_eq_true, and_true, and_false] <;>
      tauto
  · intro u hu v hv
    simp only [Finset.mem_insert, Finset.mem_filter] at hu hv
    rcases hu with rfl | ⟨hu, ku⟩ <;> rcases hv with rfl | ⟨hv, kv⟩
    · exact .inl le_rfl
    · exact .inr (kv.trans hxa)
    · exact .inl (ku.trans hxa)
    · exact hC u hu v hv
  · intro u hu v hv
    simp only [Finset.mem_union, Finset.mem_filter] at hu hv
    rcases hu with hu | ⟨hu, ku⟩ <;> rcases hv with hv | ⟨hv, kv⟩
    · exact hD u hu v hv
    · exact (cross v hv kv u hu).symm
    · exact cross u hu ku v hv
    · exact hC u hu v hv

theorem width_two_aux (n : ℕ) : ∀ s : Finset α, s.card = n →
    (∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, ¬ (Inc a b ∧ Inc a c ∧ Inc b c)) →
    ∃ C D : Finset α, s = C ∪ D ∧ (∀ u ∈ C, ∀ v ∈ C, u ≤ v ∨ v ≤ u) ∧
      ∀ u ∈ D, ∀ v ∈ D, u ≤ v ∨ v ≤ u := by
  classical
  induction n with
  | zero =>
    intro s hs _
    exact ⟨∅, ∅, by simpa using hs, by simp, by simp⟩
  | succ n ih =>
    intro s hs h3
    obtain ⟨a, ha⟩ := s.exists_maximal (Finset.card_pos.1 (by omega))
    have as : a ∈ s := ha.prop
    obtain ⟨C, D, hCD, hC, hD⟩ := ih (s.erase a) (by rw [Finset.card_erase_of_mem as]; omega)
      (fun x hx y hy z hz => h3 x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) z
        (Finset.mem_of_mem_erase hz))
    have hs' : s = insert a (C ∪ D) := by rw [← hCD, Finset.insert_erase as]
    have Cs : ∀ u ∈ C, u ∈ s := fun u hu => by
      rw [hs']; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hu)
    have Ds : ∀ u ∈ D, u ∈ s := fun u hu => by
      rw [hs']; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hu)
    by_cases hinc : ∃ u ∈ C, ∃ v ∈ D, Inc u v
    · obtain ⟨u, hu, v, hv, huv⟩ := hinc
      obtain ⟨x, hx, mx⟩ := chain_max (C.filter fun u => ∃ v ∈ D, Inc u v)
        ⟨u, Finset.mem_filter.2 ⟨hu, v, hv, huv⟩⟩ (fun p hp q hq =>
          hC p (Finset.mem_filter.1 hp).1 q (Finset.mem_filter.1 hq).1)
      obtain ⟨y, hy, my⟩ := chain_max (D.filter fun v => ∃ u ∈ C, Inc u v)
        ⟨v, Finset.mem_filter.2 ⟨hv, u, hu, huv⟩⟩ (fun p hp q hq =>
          hD p (Finset.mem_filter.1 hp).1 q (Finset.mem_filter.1 hq).1)
      obtain ⟨xC, y', hy', ixy'⟩ := Finset.mem_filter.1 hx
      obtain ⟨yD, x', hx', ix'y⟩ := Finset.mem_filter.1 hy
      have y'y : y' ≤ y := my y' (Finset.mem_filter.2 ⟨hy', x, xC, ixy'⟩)
      have x'x : x' ≤ x := mx x' (Finset.mem_filter.2 ⟨hx', y, yD, ix'y⟩)
      have ixy : Inc x y := ⟨fun k => ix'y.1 (x'x.trans k), fun k => ixy'.2 (y'y.trans k)⟩
      have hor : x ≤ a ∨ y ≤ a := by
        by_contra hc
        push Not at hc
        exact h3 a as x (Cs x xC) y (Ds y yD)
          ⟨⟨fun k => hc.1 (ha.le_of_ge (Cs x xC) k), hc.1⟩,
            ⟨fun k => hc.2 (ha.le_of_ge (Ds y yD) k), hc.2⟩, ixy⟩
      rw [hs']
      rcases hor with k | k
      · exact regroup C D a x hC hD k fun u hu v hv i =>
          mx u (Finset.mem_filter.2 ⟨hu, v, hv, i⟩)
      · rw [Finset.union_comm C D]
        exact regroup D C a y hD hC k fun v hv u hu i =>
          my v (Finset.mem_filter.2 ⟨hv, u, hu, i.2, i.1⟩)
    · have cr : ∀ u ∈ C, ∀ v ∈ D, u ≤ v ∨ v ≤ u := fun u hu v hv => by
        by_contra hc
        push Not at hc
        exact hinc ⟨u, hu, v, hv, hc.1, hc.2⟩
      refine ⟨{a}, C ∪ D, by rw [hs', Finset.insert_eq], by simp, fun u hu v hv => ?_⟩
      rcases Finset.mem_union.1 hu with hu | hu <;> rcases Finset.mem_union.1 hv with hv | hv
      · exact hC u hu v hv
      · exact cr u hu v hv
      · exact (cr v hv u hu).symm
      · exact hD u hu v hv

/-- **Dilworth for width two.** A finite set of elements of a partial order without three pairwise
incomparable members is the union of two chains. -/
theorem width_two (s : Finset α)
    (h : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, ¬ (Inc a b ∧ Inc a c ∧ Inc b c)) :
    ∃ C D : Finset α, s = C ∪ D ∧ IsChain (· ≤ ·) (C : Set α) ∧ IsChain (· ≤ ·) (D : Set α) := by
  obtain ⟨C, D, h1, h2, h3⟩ := width_two_aux _ s rfl h
  exact ⟨C, D, h1, fun u hu v hv _ => h2 u hu v hv, fun u hu v hv _ => h3 u hu v hv⟩
end dilworth

section
variable {P : Type} [Fintype P] [DecidableEq P]

/-- An extreme valid inequality from which half of its Bell part can be subtracted is a positive
multiple of `I(A:B) ≥ 0`. -/
theorem extreme_multiple (e : Finset P → ℝ) (he : Extreme e) (A B : P) (hAB : A ≠ B)
    (hpos : 0 < val e (bell A B))
    (hsub : ∀ N, 0 ≤ val e N - val e (bell A B) / 2 * N.I A B) :
    ∃ t : ℝ, 0 < t ∧ ∀ N, val e N = t * N.I A B := by
  set k := val e (bell A B) / 2 with hk
  have k0 : 0 < k := by positivity
  let e₁ : Finset P → ℝ := fun X => k * ((if X = {A} then 1 else 0) + (if X = {B} then 1 else 0)
    - (if X = {A, B} then 1 else 0))
  have v1 : ∀ N, val e₁ N = k * N.I A B := by
    intro N
    simp only [QG.val, e₁, mul_assoc, ← Finset.mul_sum, sub_mul, add_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, Network.I]
  have v2 : ∀ N, val (fun X => e X - e₁ X) N = val e N - val e₁ N := by
    intro N; simp only [QG.val, sub_mul, Finset.sum_sub_distrib]
  obtain ⟨t, ht⟩ := he.2 e₁ (fun X => e X - e₁ X)
    (fun N => by rw [v1]; exact mul_nonneg k0.le (N.I_nonneg A B))
    (fun N => by rw [v2, v1]; exact hsub N)
    (fun N => by rw [v2]; ring)
  have tb := ht (bell A B)
  rw [v1, bell_I hAB] at tb
  have t1 : t = 1 := by
    have : t * val e (bell A B) = 1 * val e (bell A B) := by rw [← tb, hk]; ring
    exact mul_right_cancel₀ hpos.ne' this
  refine ⟨k, k0, fun N => ?_⟩
  have := ht N
  rw [v1, t1, one_mul] at this
  exact this.symm

/-- **At least three pairwise incomparable negatives.** An extreme valid inequality, written without
`B` and positive on the Bell pair `AB`, all of whose negative regions contain `A`, is a positive
multiple of `I(A:B) ≥ 0`, or has three pairwise incomparable negative regions. -/
theorem three_incomparable_negatives (e : Finset P → ℝ) (he : Extreme e) (A B : P) (hAB : A ≠ B)
    (hB : ∀ X, B ∈ X → e X = 0) (hpos : 0 < val e (bell A B)) (hA : ∀ X, e X < 0 → A ∈ X) :
    (∃ t : ℝ, 0 < t ∧ ∀ N, val e N = t * N.I A B) ∨
      ∃ X Y Z : Finset P, (e X < 0 ∧ e Y < 0 ∧ e Z < 0) ∧ (¬ X ⊆ Y ∧ ¬ Y ⊆ X) ∧
        (¬ X ⊆ Z ∧ ¬ Z ⊆ X) ∧ (¬ Y ⊆ Z ∧ ¬ Z ⊆ Y) := by
  classical
  by_cases h : ∃ X Y Z : Finset P, (e X < 0 ∧ e Y < 0 ∧ e Z < 0) ∧ (¬ X ⊆ Y ∧ ¬ Y ⊆ X) ∧
        (¬ X ⊆ Z ∧ ¬ Z ⊆ X) ∧ (¬ Y ⊆ Z ∧ ¬ Z ⊆ Y)
  · exact .inr h
  · left
    obtain ⟨C, D, hCD, hC, hD⟩ := width_two (univ.filter fun X : Finset P => e X < 0)
      (fun X hX Y hY Z hZ k => h ⟨X, Y, Z, ⟨(Finset.mem_filter.1 hX).2, (Finset.mem_filter.1 hY).2,
        (Finset.mem_filter.1 hZ).2⟩, k⟩)
    exact extreme_multiple e he A B hAB hpos (theoremD_regions e he.1 A B hAB hB hA C D hC hD
      (fun X hX => by
        have : X ∈ C ∪ D := by rw [← hCD]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hX⟩
        exact (Finset.mem_union.1 this).imp id id))
end
end QGD

#print axioms QGD.width_two
#print axioms QGD.three_incomparable_negatives
