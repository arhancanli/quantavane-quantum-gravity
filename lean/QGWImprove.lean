import QGWStep

/-! # Theorem W, one step: if `I(A:B) > 0`, some Bell pairs can be taken out of `K` -/

namespace QGW
open Finset QG

section
variable {P : Type} [DecidableEq P]

/-- A min cut of `AB` inside `K` with no smaller min cut inside it. -/
theorem smallest (N : Network P) (X : Finset P) (K : Finset N.V) (hK : N.IsCut X K)
    (hKS : cut N.w K = N.S X) : ∃ K₁ ⊆ K, N.IsCut X K₁ ∧ cut N.w K₁ = N.S X ∧
      ∀ U ⊆ K₁, N.IsCut X U → U ≠ K₁ → cut N.w K₁ < cut N.w U := by
  classical
  obtain ⟨K₁, h1, h2⟩ := (K.powerset.filter fun U => N.IsCut X U ∧ cut N.w U = N.S X).exists_min_image
    Finset.card ⟨K, by simp [hK, hKS]⟩
  simp only [Finset.mem_filter, Finset.mem_powerset] at h1 h2
  refine ⟨K₁, h1.1, h1.2.1, h1.2.2, fun U hU hUX hne => ?_⟩
  rw [h1.2.2]
  refine lt_of_le_of_ne (N.S_le hUX) fun e => ?_
  have := h2 U ⟨hU.trans h1.1, hUX, e.symm⟩
  exact hne (Finset.eq_of_subset_of_card_le hU this)

/-- **One step.** -/
theorem improve (N : Network P) (A B : P) (hAB : A ≠ B) (K : Finset N.V) (hK : N.IsCut {A, B} K)
    (hKS : cut N.w K = N.S {A, B}) (p : N.V → N.V)
    (hp : ∀ x y, x ∈ K → y ∈ K → x ≠ N.term A → x ≠ N.term B → y ≠ N.term A → y ≠ N.term B →
      x ≠ y → 0 < N.w x y → p x = y ∨ p y = x) (hI : 0 < N.I A B) :
    ∃ (w' : N.V → N.V → ℝ) (hs : ∀ u v, w' u v = w' v u) (h0 : ∀ u v, 0 ≤ w' u v) (d : ℝ), 0 < d ∧
      (∀ u v, w' u v ≤ N.w u v) ∧ (∀ u v, ¬ (u ∈ K ∧ v ∈ K) → w' u v = N.w u v) ∧
      ∀ X, (N.reweight w' hs h0).S X = N.S X - if (A ∈ X ↔ B ∈ X) then 0 else d := by
  classical
  haveI : Finite P := Finite.of_injective N.term N.term_inj
  cases nonempty_fintype P
  obtain ⟨K₁, sub, hK₁, hK₁S, strict⟩ := smallest N _ K hK hKS
  have reach : Relation.ReflTransGen (Allowed N A B K₁) (N.term A) (N.term B) := by
    by_contra h
    exact absurd (blocked N A B hAB K₁ hK₁ hK₁S p (fun x y hx hy => hp x y (sub hx) (sub hy)) h)
      (not_le.2 hI)
  obtain ⟨δ, d1, d2, d3, d4, d5⟩ := walk_delta (w := N.w) K₁ (Tight N A B) (N.term A)
    (fun C h => h.1) _ (fun x y h => h) N.w_symm _ reach
  have aK : N.term A ∈ K₁ := (hK₁ A).2 (by simp)
  have bK : N.term B ∈ K₁ := (hK₁ B).2 (by simp)
  have tK : ∀ q, N.term q ∈ K₁ → q = A ∨ q = B := fun q h => by simpa using (hK₁ q).1 h
  have δ0 := cut_nonneg d2
  have δz : ∀ U : Finset N.V, ((∀ u ∈ U, u ∉ K₁) ∨ K₁ ⊆ U) → cut δ U = 0 :=
    cut_zero fun u v h => ⟨(d3 u v h).1, (d3 u v h).2.1⟩
  -- the parties in a cut
  let par : Finset N.V → Finset P := fun U => univ.filter fun q => N.term q ∈ U
  have hpar : ∀ X U, N.IsCut X U → par U = X := fun X U h => by
    ext q; simpa [par] using h q
  -- the size of the step
  obtain ⟨d, dpos, hd⟩ := small (ι := (N.V × N.V) ⊕ (Finset N.V ⊕ Finset N.V))
    (Sum.elim (fun e => N.w e.1 e.2) (Sum.elim (fun U => cut N.w U - N.S (par U))
      (fun U => cut N.w U - cut N.w K₁)))
    (Sum.elim (fun e => δ e.1 e.2) (Sum.elim (fun U => cut δ U) (fun U => cut δ U)))
    (by rintro (e | U | U) <;> simp [d2, δ0])
  have hd1 : ∀ u v, 0 < N.w u v → d * δ u v ≤ N.w u v := fun u v => hd (.inl (u, v))
  have hd2 : ∀ U, 0 < cut N.w U - N.S (par U) → d * cut δ U ≤ cut N.w U - N.S (par U) :=
    fun U => hd (.inr (.inl U))
  have hd3 : ∀ U, 0 < cut N.w U - cut N.w K₁ → d * cut δ U ≤ cut N.w U - cut N.w K₁ :=
    fun U => hd (.inr (.inr U))
  let w' : N.V → N.V → ℝ := fun u v => N.w u v - d * δ u v
  have cw : ∀ U, cut w' U = cut N.w U - d * cut δ U := cut_sub_smul N.w δ d
  have hs : ∀ u v, w' u v = w' v u := fun u v => by simp only [w']; rw [N.w_symm u v, d1 u v]
  have h0 : ∀ u v, 0 ≤ w' u v := fun u v => by
    simp only [w']
    by_cases h : δ u v = 0
    · rw [h, mul_zero, sub_zero]; exact N.w_nonneg u v
    · linarith [hd1 u v (d3 u v h).2.2]
  have hle : ∀ u v, w' u v ≤ N.w u v := fun u v => by
    simp only [w']; linarith [mul_nonneg dpos.le (d2 u v)]
  -- regions with `A` and without `B`
  have m1 : ∀ X, A ∈ X → B ∉ X → (N.reweight w' hs h0).S X = N.S X - d := by
    intro X hA hB
    have tight : ∀ U, N.IsCut X U → cut N.w U = N.S X → cut δ U = 1 := fun U hU e => by
      have hb : N.term B ∉ U := fun h => hB ((hU B).1 h)
      have := d5 U ⟨(hU A).2 hA, hb, fun C' h => by
        rw [e]; exact N.S_le fun q => (h q).trans (hU q)⟩
      rw [this, if_neg hb]
    apply le_antisymm
    · obtain ⟨U, hU, e⟩ := N.exists_S X
      refine (N.reweight_le hs h0 hU).trans ?_
      rw [cw, e, tight U hU e, mul_one]
    · refine N.le_reweight hs h0 fun U hU => ?_
      rw [cw]
      rcases (N.S_le hU).eq_or_lt with e | e
      · rw [tight U hU e.symm, mul_one, e]
      · have := hd2 U (by rw [hpar X U hU]; linarith)
        rw [hpar X U hU] at this
        linarith
  -- regions without `A` and `B`
  have m2 : ∀ X, A ∉ X → B ∉ X → (N.reweight w' hs h0).S X = N.S X := by
    intro X hA hB
    apply le_antisymm
    · obtain ⟨U, hU, e⟩ := N.exists_S X
      refine (N.reweight_le hs h0 hU).trans ?_
      rw [cw, e]
      linarith [mul_nonneg dpos.le (δ0 U)]
    · refine N.le_reweight hs h0 fun U hU => ?_
      have pm := posimod hs h0 U K₁
      have e1 : cut w' K₁ = cut N.w K₁ := by rw [cw, δz K₁ (.inr subset_rfl)]; ring
      have e2 : N.S X ≤ cut w' (U \ K₁) := by
        rw [cw, δz (U \ K₁) (.inl fun u hu => (Finset.mem_sdiff.1 hu).2), mul_zero, sub_zero]
        refine N.S_le fun q => ?_
        rw [Finset.mem_sdiff, hU q]
        refine ⟨fun h => h.1, fun h => ⟨h, fun h' => ?_⟩⟩
        rcases tK q h' with rfl | rfl
        · exact hA h
        · exact hB h
      have e3 : cut N.w K₁ ≤ cut w' (K₁ \ U) := by
        by_cases hne : K₁ \ U = K₁
        · rw [hne, e1]
        have hcut : N.IsCut {A, B} (K₁ \ U) := fun q => by
          rw [Finset.mem_sdiff, hK₁ q]
          refine ⟨fun h => h.1, fun h => ⟨h, fun h' => ?_⟩⟩
          have h' := (hU q).1 h'
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl
          · exact hA h'
          · exact hB h'
        have lt := strict _ Finset.sdiff_subset hcut hne
        have := hd3 (K₁ \ U) (by linarith)
        rw [cw]; linarith
      linarith
  refine ⟨w', hs, h0, d, dpos, hle, fun u v h => ?_, fun X => ?_⟩
  · have : δ u v = 0 := by
      by_contra hne
      exact h ⟨sub (d3 u v hne).1, sub (d3 u v hne).2.1⟩
    simp only [w', this, mul_zero, sub_zero]
  · by_cases hA : A ∈ X <;> by_cases hB : B ∈ X
    · rw [if_pos (by simp [hA, hB]), sub_zero, ← Network.S_compl, ← N.S_compl]
      exact m2 _ (by simp [hA]) (by simp [hB])
    · rw [if_neg (by simp [hA, hB])]; exact m1 X hA hB
    · rw [if_neg (by simp [hA, hB]), ← Network.S_compl, ← N.S_compl]
      exact m1 _ (by simp [hA]) (by simp [hB])
    · rw [if_pos (by simp [hA, hB]), sub_zero]; exact m2 X hA hB
end
end QGW
