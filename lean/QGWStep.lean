import QGWGraph
import QGWStar
import QGThmA

/-! # One extraction step for Theorem W -/

namespace QG
open Finset

/-- The network `N` with other weights: same vertices, same parties. -/
def Network.reweight {P : Type} (N : Network P) (w' : N.V → N.V → ℝ) (hs : ∀ u v, w' u v = w' v u)
    (h0 : ∀ u v, 0 ≤ w' u v) : Network P where
  V := N.V
  w := w'
  w_symm := hs
  w_nonneg := h0
  term := N.term
  term_inj := N.term_inj

section
variable {P : Type} (N : Network P) {w' : N.V → N.V → ℝ} (hs : ∀ u v, w' u v = w' v u)
  (h0 : ∀ u v, 0 ≤ w' u v)

/-- The entropies of the reweighted network: minimum over the same cuts with the new weights. -/
theorem Network.reweight_S (X : Finset P) :
    (N.reweight w' hs h0).S X = (N.cuts X).inf' (N.cuts_nonempty X) (cut w') := rfl

theorem Network.reweight_le {X : Finset P} {U : Finset N.V} (h : N.IsCut X U) :
    (N.reweight w' hs h0).S X ≤ cut w' U := (N.reweight w' hs h0).S_le h

theorem Network.reweight_exists (X : Finset P) :
    ∃ U, N.IsCut X U ∧ cut w' U = (N.reweight w' hs h0).S X := (N.reweight w' hs h0).exists_S X

theorem Network.le_reweight {X : Finset P} {s : ℝ} (h : ∀ U, N.IsCut X U → s ≤ cut w' U) :
    s ≤ (N.reweight w' hs h0).S X := (N.reweight w' hs h0).le_S h
end
end QG

namespace QGW
open Finset QG

section
variable {V : Type} [Fintype V] [DecidableEq V] {w : V → V → ℝ}

/-- One edge `yz` of weight 1. -/
def edge (y z u v : V) : ℝ := if (u = y ∧ v = z) ∨ (u = z ∧ v = y) then 1 else 0

theorem cut_edge {y z : V} (h : y ≠ z) (U : Finset V) :
    cut (edge y z) U = if (y ∈ U ↔ z ∈ U) then 0 else 1 := by
  obtain ⟨U', hU, e⟩ := (bell y z).exists_S U
  have hUX : U' = U := by ext p; exact hU p
  rw [hUX] at e
  rw [← bell_S h U, ← e]
  rfl

/-- **Allowed walks.** If `y` can be reached from `a` by steps `x → x'` along edges inside `K` such
that no cut in the family `T` contains `x'` and not `x`, there are weights `δ` on the edges inside
`K` such that every cut around `a` without `y` has `δ`-weight at least 1, and those in `T` exactly 1. -/
theorem walk_delta (K : Finset V) (T : Finset V → Prop) (a : V) (hT : ∀ C, T C → a ∈ C)
    (r : V → V → Prop) (hr : ∀ x y, r x y → x ∈ K ∧ y ∈ K ∧ 0 < w x y ∧ ∀ C, T C → y ∈ C → x ∈ C)
    (hs : ∀ u v, w u v = w v u) (y : V) (h : Relation.ReflTransGen r a y) :
    ∃ δ : V → V → ℝ, (∀ u v, δ u v = δ v u) ∧ (∀ u v, 0 ≤ δ u v) ∧
      (∀ u v, δ u v ≠ 0 → u ∈ K ∧ v ∈ K ∧ 0 < w u v) ∧
      (∀ U, a ∈ U → (if y ∈ U then 0 else 1) ≤ cut δ U) ∧
      ∀ C, T C → cut δ C = if y ∈ C then 0 else 1 := by
  induction h with
  | refl => exact ⟨fun _ _ => 0, fun _ _ => rfl, fun _ _ => le_rfl, fun _ _ h => absurd rfl h,
      fun U hU => by simp [hU, cut], fun C hC => by simp [hT C hC, cut]⟩
  | @tail y z _ hyz ih =>
    obtain ⟨δ, d1, d2, d3, d4, d5⟩ := ih
    obtain ⟨yK, zK, wyz, al⟩ := hr y z hyz
    by_cases e : y = z
    · subst e; exact ⟨δ, d1, d2, d3, d4, d5⟩
    refine ⟨fun u v => δ u v + edge y z u v, fun u v => ?_, fun u v => ?_, fun u v h => ?_,
      fun U hU => ?_, fun C hC => ?_⟩
    · change δ u v + edge y z u v = δ v u + edge y z v u
      rw [d1 u v]; congr 1
      unfold edge
      congr 1
      exact propext ⟨fun h => h.elim (fun h => .inr ⟨h.2, h.1⟩) (fun h => .inl ⟨h.2, h.1⟩),
        fun h => h.elim (fun h => .inr ⟨h.2, h.1⟩) (fun h => .inl ⟨h.2, h.1⟩)⟩
    · exact add_nonneg (d2 u v) (by unfold edge; split_ifs <;> simp)
    · by_cases h1 : δ u v = 0
      · by_cases h2 : (u = y ∧ v = z) ∨ (u = z ∧ v = y)
        · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨yK, zK, wyz⟩
          · exact ⟨zK, yK, by rwa [hs]⟩
        · exact absurd (by simp [h1, edge, h2]) h
      · exact d3 u v h1
    · rw [cut_add, cut_edge e]
      have := d4 U hU
      by_cases h1 : y ∈ U <;> by_cases h2 : z ∈ U <;> simp [h1, h2] at this ⊢ <;> linarith
    · rw [cut_add, cut_edge e, d5 C hC]
      have := al C hC
      by_cases h1 : y ∈ C <;> by_cases h2 : z ∈ C <;> simp [h1, h2] at this ⊢

/-- One small number for finitely many strict inequalities. -/
theorem small {ι : Type} [Fintype ι] (a b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) :
    ∃ d : ℝ, 0 < d ∧ ∀ i, 0 < a i → d * b i ≤ a i := by
  classical
  suffices h : ∀ s : Finset ι, ∃ d : ℝ, 0 < d ∧ ∀ i ∈ s, 0 < a i → d * b i ≤ a i by
    obtain ⟨d, h1, h2⟩ := h univ
    exact ⟨d, h1, fun i => h2 i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert i s _ ih =>
    obtain ⟨d, h1, h2⟩ := ih
    by_cases ha : 0 < a i
    · have hb' : 0 < b i + 1 := by linarith [hb i]
      refine ⟨min d (a i / (b i + 1)), lt_min h1 (div_pos ha hb'), fun j hj hj' => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · have h3 : a j / (b j + 1) * (b j + 1) = a j := div_mul_cancel₀ _ hb'.ne'
        have h4 := min_le_right d (a j / (b j + 1))
        have h5 := div_pos ha hb'
        nlinarith [mul_le_mul_of_nonneg_right h4 (hb j)]
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (hb j)).trans (h2 j hj hj')
    · refine ⟨d, h1, fun j hj hj' => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact absurd hj' ha
      · exact h2 j hj hj'

theorem cut_sub_smul (w δ : V → V → ℝ) (d : ℝ) (U : Finset V) :
    cut (fun u v => w u v - d * δ u v) U = cut w U - d * cut δ U := by
  simp [cut, Finset.sum_sub_distrib, Finset.mul_sum]

theorem cut_zero {δ : V → V → ℝ} {K : Finset V} (h : ∀ u v, δ u v ≠ 0 → u ∈ K ∧ v ∈ K)
    (U : Finset V) (hU : (∀ u ∈ U, u ∉ K) ∨ K ⊆ U) : cut δ U = 0 := by
  refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
  by_contra hne
  obtain ⟨h1, h2⟩ := h u v hne
  rcases hU with hU | hU
  · exact hU u hu h1
  · exact (Finset.mem_compl.1 hv) (hU h2)
end

section
variable {P : Type} [DecidableEq P]

/-- A cut around `A`, without `B`, of minimum weight among the cuts with the same parties. -/
def Tight (N : Network P) (A B : P) (C : Finset N.V) : Prop :=
  N.term A ∈ C ∧ N.term B ∉ C ∧
    ∀ C' : Finset N.V, (∀ p, N.term p ∈ C' ↔ N.term p ∈ C) → cut N.w C ≤ cut N.w C'

/-- The step `x → y` inside `K` is allowed: no tight cut contains `y` and not `x`. -/
def Allowed (N : Network P) (A B : P) (K : Finset N.V) (x y : N.V) : Prop :=
  x ∈ K ∧ y ∈ K ∧ 0 < N.w x y ∧ ∀ C, Tight N A B C → y ∈ C → x ∈ C

/-- **Steps 3 and 4.** Let `K` be a min cut of `AB` whose inside has a pointer map `p`. If `B` cannot
be reached from `A` by allowed steps then `I(A:B) ≤ 0`. -/
theorem blocked (N : Network P) (A B : P) (hAB : A ≠ B) (K : Finset N.V) (hK : N.IsCut {A, B} K)
    (hKS : cut N.w K = N.S {A, B}) (p : N.V → N.V)
    (hp : ∀ x y, x ∈ K → y ∈ K → x ≠ N.term A → x ≠ N.term B → y ≠ N.term A → y ≠ N.term B →
      x ≠ y → 0 < N.w x y → p x = y ∨ p y = x)
    (hB : ¬ Relation.ReflTransGen (Allowed N A B K) (N.term A) (N.term B)) : N.I A B ≤ 0 := by
  classical
  have aK : N.term A ∈ K := (hK A).2 (by simp)
  have bK : N.term B ∈ K := (hK B).2 (by simp)
  have tK : ∀ q, N.term q ∈ K → q = A ∨ q = B := fun q h => by simpa using (hK q).1 h
  obtain ⟨R, mR⟩ : ∃ R : Finset N.V, ∀ v, v ∈ R ↔ v ∈ K ∧
      Relation.ReflTransGen (Allowed N A B K) (N.term A) v := 
    ⟨K.filter fun v => Relation.ReflTransGen (Allowed N A B K) (N.term A) v, fun v => by simp⟩
  have hRK : R ⊆ K := fun v hv => ((mR v).1 hv).1
  have aR : N.term A ∈ R := (mR _).2 ⟨aK, .refl⟩
  have bR : N.term B ∉ R := fun h => hB ((mR _).1 h).2
  -- every edge from `R` to `K - R` is blocked
  have bl : ∀ x y, x ∈ R → y ∈ K → y ∉ R → 0 < N.w x y → ∃ C, Tight N A B C ∧ y ∈ C ∧ x ∉ C := by
    intro x y hx hy hy' hw
    by_contra hcon
    push Not at hcon
    exact hy' ((mR y).2 ⟨hy, ((mR x).1 hx).2.tail ⟨hRK hx, hy, hw, hcon⟩⟩)
  have hD : ∀ x y, x ∈ R → y ∈ K → y ∉ R → 0 < N.w x y → x ≠ N.term A ∧ y ≠ N.term B := by
    intro x y hx hy hy' hw
    obtain ⟨C, hC, h1, h2⟩ := bl x y hx hy hy' hw
    exact ⟨fun e => h2 (e ▸ hC.1), fun e => hC.2.1 (e ▸ h1)⟩
  -- a default tight cut
  obtain ⟨C₀, hC₀, hC₀S⟩ := N.exists_S {A}
  have t₀ : Tight N A B C₀ := ⟨(hC₀ A).2 (by simp), fun h => by
    have := (hC₀ B).1 h; simp [hAB.symm] at this, fun C' h => by
      rw [hC₀S]; exact N.S_le fun q => (h q).trans (hC₀ q)⟩
  let ex : N.V → Prop := fun v => (v ∈ R ∧ p v ∈ K ∧ p v ∉ R ∧ 0 < N.w v (p v)) ∨
    (v ∈ K ∧ v ∉ R ∧ p v ∈ R ∧ 0 < N.w v (p v))
  have hex : ∀ v, ex v → ∃ C, Tight N A B C ∧ (v ∈ R → p v ∈ C ∧ v ∉ C) ∧
      (v ∉ R → v ∈ C ∧ p v ∉ C) := by
    rintro v (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · obtain ⟨C, c1, c2, c3⟩ := bl v (p v) h1 h2 h3 h4
      exact ⟨C, c1, fun _ => ⟨c2, c3⟩, fun h => absurd h1 h⟩
    · obtain ⟨C, c1, c2, c3⟩ := bl (p v) v h3 h1 h2 (by rwa [N.w_symm])
      exact ⟨C, c1, fun h => absurd h h2, fun _ => ⟨c2, c3⟩⟩
  choose! C hC1 hC2 hC3 using hex
  obtain ⟨L, L1, L2, L3⟩ := labels p ex (Tight N A B) C C₀ hC1 t₀
  have ncut : ∀ v, ∀ M : Finset N.V, M ⊆ K → N.term A ∉ M → N.term B ∉ M →
      cut N.w (L v) ≤ cut N.w (L v ∪ M) ∧ cut N.w (L v) ≤ cut N.w (L v \ M) := by
    intro v M hM ha hb
    have hq : ∀ q, N.term q ∉ M := fun q hq => by
      rcases tK q (hM hq) with rfl | rfl
      · exact ha hq
      · exact hb hq
    exact ⟨(L1 v).2.2 _ fun q => by simp [hq q], (L1 v).2.2 _ fun q => by simp [hq q]⟩
  obtain ⟨P', Q', aP, bP, bQ, aQ, PK, QK, le⟩ := inequality_star N.w_symm N.w_nonneg K R (N.term A) (N.term B)
    aR bR hRK bK L (fun v => (L1 v).1) (fun v => (L1 v).2.1) ncut
    (by
      intro x y hx hy hxa hya hw
      by_cases e : x = y
      · rw [e]
      have hxb : x ≠ N.term B := fun h => bR (h ▸ hx)
      have hyb : y ≠ N.term B := fun h => bR (h ▸ hy)
      rcases hp x y (hRK hx) (hRK hy) hxa hxb hya hyb e hw with h | h
      · rw [L3 x (by rintro (⟨-, -, h3, -⟩ | ⟨-, h2, -, -⟩); exacts [h3 (h ▸ hy), h2 hx]), h]
      · rw [L3 y (by rintro (⟨-, -, h3, -⟩ | ⟨-, h2, -, -⟩); exacts [h3 (h ▸ hx), h2 hy]), h])
    (by
      intro x y hx hy hx' hy' hxb hyb hw
      by_cases e : x = y
      · rw [e]
      have hxa : x ≠ N.term A := fun h => hx' (h ▸ aR)
      have hya : y ≠ N.term A := fun h => hy' (h ▸ aR)
      rcases hp x y hx hy hxa hxb hya hyb e hw with h | h
      · rw [L3 x (by rintro (⟨h1, -, -, -⟩ | ⟨-, -, h3, -⟩); exacts [hx' h1, hy' (h ▸ h3)]), h]
      · rw [L3 y (by rintro (⟨h1, -, -, -⟩ | ⟨-, -, h3, -⟩); exacts [hy' h1, hx' (h ▸ h3)]), h]) hD
  -- every edge of `D` is reversed at one of its ends at least
  have hrev : ∑ x, ∑ y, N.w x y * (if x ∈ R ∧ y ∈ K ∧ y ∉ R then 1 - rev L x y else 0) ≤ 0 := by
    refine Finset.sum_nonpos fun x _ => Finset.sum_nonpos fun y _ => ?_
    by_cases c : x ∈ R ∧ y ∈ K ∧ y ∉ R
    · obtain ⟨hx, hy, hy'⟩ := c
      rw [if_pos ⟨hx, hy, hy'⟩]
      rcases (N.w_nonneg x y).eq_or_lt with hw | hw
      · rw [← hw, zero_mul]
      refine mul_nonpos_of_nonneg_of_nonpos hw.le ?_
      obtain ⟨hxa, hyb⟩ := hD x y hx hy hy' hw
      have hxb : x ≠ N.term B := fun h => bR (h ▸ hx)
      have hya : y ≠ N.term A := fun h => hy' (h ▸ aR)
      have e : x ≠ y := fun h => hy' (h ▸ hx)
      unfold rev
      rcases hp x y (hRK hx) hy hxa hxb hya hyb e hw with h | h
      · have hx1 : ex x := .inl ⟨hx, h ▸ hy, h ▸ hy', h ▸ hw⟩
        have h1 := hC2 x hx1 hx
        rw [← L2 x hx1, h] at h1
        rw [if_pos ⟨h1.2, h1.1⟩]
        split_ifs <;> norm_num
      · have hy1 : ex y := .inr ⟨hy, hy', h ▸ hx, by rw [h, N.w_symm]; exact hw⟩
        have h1 := hC3 y hy1 hy'
        rw [← L2 y hy1, h] at h1
        rw [if_pos (c := y ∈ L y ∧ x ∉ L y) h1]
        split_ifs <;> norm_num
    · rw [if_neg c, mul_zero]
  have cP : N.IsCut {A} P' := fun q => by
    constructor
    · intro h
      rcases tK q (PK h) with rfl | rfl
      · simp
      · exact absurd h bP
    · intro h; rw [Finset.mem_singleton.1 h]; exact aP
  have cQ : N.IsCut {B} Q' := fun q => by
    constructor
    · intro h
      rcases tK q (QK h) with rfl | rfl
      · exact absurd h aQ
      · simp
    · intro h; rw [Finset.mem_singleton.1 h]; exact bQ
  have h1 := N.S_le cP
  have h2 := N.S_le cQ
  unfold Network.I
  linarith
end
end QGW
