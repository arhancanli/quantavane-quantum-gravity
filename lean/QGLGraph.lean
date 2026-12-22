import QGLFun
import QGDChain

/-! # Theorem L, part 2: the new graph (construction of `QGD.theoremD_graph`, with extra Farkas rows
for the sets of labels without `A`, `B`, as in Theorem A) -/

namespace QGL
open Finset QG QGC QGD

section
variable {P : Type} [DecidableEq P]

/-- **Theorem L, graph form.** `N` is a finite weighted graph with parties `P`, `A ≠ B`, `X i` any
finite nonempty family of regions without `A`, `B`, and `F₁` one chain of regions without `B`.
With `g = I(A:B)/2` there is a graph `N'` with the same parties such that
`S'(A X_i) ≤ S(A X_i) - g` for all `i`, `S'(A Z) ≥ S(A Z) - g` for all `Z ∈ F₁`,
`S'(Y) = S(Y)` for all `Y` without `A`, `B`, and `S'(AB) = S(AB)`. -/
theorem theoremL_graph [Fintype P] (N : Network P) (A B : P) (hAB : A ≠ B)
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (X : ι → Finset P) (hX : ∀ i, A ∉ X i ∧ B ∉ X i)
    (F₁ : Finset (Finset P)) (c₁ : IsChain (· ⊆ ·) (F₁ : Set (Finset P)))
    (hF₁ : ∀ Z ∈ F₁, B ∉ Z) :
    ∃ N' : Network P,
      (∀ i, N'.S (insert A (X i)) ≤ N.S (insert A (X i)) - N.I A B / 2) ∧
      (∀ Z ∈ F₁, N.S (insert A Z) - N.I A B / 2 ≤ N'.S (insert A Z)) ∧
      (∀ Y : Finset P, A ∉ Y → B ∉ Y → N'.S Y = N.S Y) ∧
      N'.S {A, B} = N.S {A, B} := by
  classical
  obtain ⟨K, hK, hKS⟩ := N.exists_S {A, B}
  choose U hU hUS using fun i => N.exists_S (insert A (X i))
  let lab : N.V → Finset ι := fun v => univ.filter fun i => v ∈ U i
  have hlab : ∀ i v, lab v ∈ HH i ↔ v ∈ U i := by
    intro i v; simp [HH, lab]
  have aK : N.term A ∈ K := (hK A).2 (by simp)
  have bK : N.term B ∈ K := (hK B).2 (by simp)
  have tK : ∀ p, p ≠ A → p ≠ B → N.term p ∉ K := fun p h1 h2 h => by
    have := (hK p).1 h
    simp [h1, h2] at this
  have aU : ∀ i, N.term A ∈ U i := fun i => (hU i A).2 (by simp)
  have bU : ∀ i, N.term B ∉ U i := fun i h => by
    have := (hU i B).1 h
    simp [hAB.symm, (hX i).2] at this
  have labA : lab (N.term A) = univ := by simp [lab, aU]
  have labB : lab (N.term B) = ∅ := by simp [lab, bU]
  have hne : (univ : Finset ι) ≠ ∅ := Finset.univ_nonempty.ne_empty
  have hs := N.w_symm
  have h0 := N.w_nonneg
  let c : Finset ι → Finset ι → ℝ := push lab (win N.w K)
  let W : Finset ι → ℝ := WL N.w K lab
  have win0 : ∀ u v, 0 ≤ win N.w K u v := fun u v => by unfold win; split_ifs <;> simp [h0]
  have winS : ∀ u v, win N.w K u v = win N.w K v u := fun u v => by
    unfold win; rw [hs u v]; simp only [and_comm]
  have wout0 : ∀ u v, 0 ≤ wout N.w K u v := fun u v => by unfold wout; split_ifs <;> simp [h0]
  have woutS : ∀ u v, wout N.w K u v = wout N.w K v u := fun u v => by
    unfold wout; rw [hs u v]; simp only [and_comm]
  have KW : ∑ x, W x = cut N.w K := by
    have := WL_sum (w := N.w) K lab (fun _ => 1)
    simp only [mul_one] at this
    rw [this, cut_if]
  -- terminals inside `K`
  have inK : ∀ q, N.term q ∈ K → q = A ∨ q = B := fun q h => by
    by_contra hc
    push Not at hc
    exact tK q hc.1 hc.2 h
  -- the graph outside of the cube part
  let φ : N.V → N.V ⊕ Finset ι := fun v => if v ∈ K then Sum.inr (lab v) else Sum.inl v
  have φin : ∀ v, v ∈ K → φ v = Sum.inr (lab v) := fun v h => by simp [φ, h]
  have φout : ∀ v, v ∉ K → φ v = Sum.inl v := fun v h => by simp [φ, h]
  let dn : Finset (N.V ⊕ Finset ι) → Finset N.V := fun U' => univ.filter fun v => φ v ∈ U'
  let tr : Finset (N.V ⊕ Finset ι) → Finset (Finset ι) := fun U' =>
    univ.filter fun q => Sum.inr q ∈ U'
  have dn_in : ∀ U', ∀ v ∈ K, (v ∈ dn U' ↔ lab v ∈ tr U') := fun U' v hv => by
    simp [dn, tr, φin v hv]
  -- rows: a region `Z` of the chain together with a cut of the new graph for `A Z`
  let R : Finset (Finset P) → Type := fun F => {s : Finset P × Finset (N.V ⊕ Finset ι) //
    s.1 ∈ F ∧ ∀ p, φ (N.term p) ∈ s.2 ↔ p ∈ insert A s.1}
  have hT : ∀ F : Finset (Finset P), (∀ Z ∈ F, B ∉ Z) → ∀ r : R F,
      univ ∈ tr r.1.2 ∧ ∅ ∉ tr r.1.2 := by
    intro F hF r
    constructor
    · have := (r.2.2 A).2 (by simp)
      rw [φin _ aK, labA] at this
      simpa [tr] using this
    · intro h
      have := (r.2.2 B).1 (by rw [φin _ bK, labB]; simpa [tr] using h)
      simp [hAB.symm, hF _ r.2.1] at this
  -- one fractional function for a whole chain
  have F : ∀ F : Finset (Finset P), IsChain (· ⊆ ·) (F : Set (Finset P)) → (∀ Z ∈ F, B ∉ Z) →
      ∀ y : R F → ℝ, (∀ r, 0 ≤ y r) → ∀ ψ : Finset ι → ℝ, ψ ∅ = 0 → ψ univ = ∑ r, y r →
      2 * ∑ r, y r * (N.S (insert A r.1.1) - cut (wout N.w K) (dn r.1.2)) ≤ tv c ψ
        + 2 * ∑ x, W x * |ψ x - ∑ r, y r * ind (tr r.1.2) x| := by
    intro F cF hF y y0 ψ e1 e2
    have h1 := frac_K_chain N K lab (fun r : R F => insert A r.1.1)
      (fun r s => (cF.total r.2.1 s.2.1).imp (Finset.insert_subset_insert A)
        (Finset.insert_subset_insert A)) y y0 ψ
      (fun x => ∑ r, y r * ind (tr r.1.2) x) (fun v => ∑ r, y r * ind (dn r.1.2) v)
      (fun v hv => Finset.sum_congr rfl fun r _ => by simp only [ind, dn_in r.1.2 v hv])
      (fun q hq => by
        rcases inK q hq with h | h
        · subst h; rw [labA, e2]; simp
        · subst h; rw [labB, e1]; symm
          refine Finset.sum_eq_zero fun r _ => ?_
          simp [hAB.symm, hF _ r.2.1])
      (fun q _ => Finset.sum_congr rfl fun r _ => by
        have : N.term q ∈ dn r.1.2 ↔ q ∈ insert A r.1.1 := by
          rw [← r.2.2 q]; simp [dn]
        simp only [ind, this])
    have h2 := tv_sum woutS wout0 y y0 (fun r : R F => dn r.1.2)
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  -- sets of labels without `A`, `B`
  let R₀ : Type := {V : Finset (Finset ι) // univ ∉ V ∧ ∅ ∉ V}
  have wz : tv (wout N.w K) (fun _ => (0 : ℝ)) = 0 := by simp [tv]
  have FA : ∀ b, 0 ≤ b → ∀ ψ : Finset ι → ℝ, ψ ∅ = 0 → ψ univ = b →
      2 * (b * N.S {A}) ≤ tv c ψ + 2 * ∑ x, W x * |ψ x| := by
    intro b hb ψ e1 e2
    have h1 := frac_K N K lab {A} b hb ψ (fun _ => 0) (fun _ => 0) (fun _ _ => rfl)
      (fun q hq => by
        rcases inK q hq with h | h
        · subst h; rw [labA, e2]; simp
        · subst h; rw [labB, e1]; simp [hAB.symm])
      (fun q hq => by
        have : q ≠ A := fun h => hq (h ▸ aK)
        simp [this])
    simp only [sub_zero] at h1
    linarith
  have FB : ∀ b, 0 ≤ b → ∀ ψ : Finset ι → ℝ, ψ ∅ = 0 → ψ univ = b →
      2 * (b * N.S {B}) ≤ tv c ψ + 2 * ∑ x, W x * |b - ψ x| := by
    intro b hb ψ e1 e2
    have h1 := frac_K N K lab {B} b hb (fun x => b - ψ x) (fun _ => 0) (fun _ => 0) (fun _ _ => rfl)
      (fun q hq => by
        rcases inK q hq with h | h
        · subst h; rw [labA, e2]; simp [hAB]
        · subst h; rw [labB, e1]; simp)
      (fun q hq => by
        have : q ≠ B := fun h => hq (h ▸ bK)
        simp [this])
    have h2 : tv c (fun x => b - ψ x) = tv c ψ := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [abs_sub_comm (ψ x)]
      congr 2; ring
    simp only [sub_zero] at h1
    change _ ≤ tv c (fun x => b - ψ x) + _ + _ at h1
    linarith
  have hg : N.S {A} + N.S {B} = 2 * (N.I A B / 2) + ∑ x, W x := by
    rw [KW, hKS]; unfold Network.I; ring
  -- Farkas' lemma: new weights on all pairs of labels
  obtain ⟨v, v0, hv⟩ := farkas
    (ι := R F₁ ⊕ (R₀ ⊕ ι)) (κ := Finset ι × Finset ι)
    (fun s e => match s with
      | .inl r => |ind (tr r.1.2) e.1 - ind (tr r.1.2) e.2|
      | .inr (.inl V) => |ind V.1 e.1 - ind V.1 e.2|
      | .inr (.inr i) => - |ind (HH i) e.1 - ind (HH i) e.2|)
    (fun s => match s with
      | .inl r => N.S (insert A r.1.1) - cut (wout N.w K) (dn r.1.2) - N.I A B / 2
      | .inr (.inl V) => ∑ x, W x * ind V.1 x
      | .inr (.inr i) => - (cut c (HH i) - N.I A B / 2)) (by
      intro y y0 hy
      have key := dualL c (push_nonneg lab win0) (push_symm lab winS) W (WL_nonneg K lab h0)
        (N.I A B / 2) (N.S {A}) (N.S {B})
        (fun r : R F₁ => tr r.1.2) (fun V : R₀ => V.1) (hT F₁ hF₁) (fun V => V.2)
        (fun r => N.S (insert A r.1.1) - cut (wout N.w K) (dn r.1.2))
        (F F₁ c₁ hF₁) FA FB hg
        (fun r => y (.inl r)) (fun _ => y0 _) (fun V => y (.inr (.inl V))) (fun _ => y0 _)
        (fun i => y (.inr (.inr i))) (fun _ => y0 _) (by
          intro x x'
          have := hy (x, x')
          rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at this
          simp only [mul_neg, Finset.sum_neg_distrib] at this
          linarith)
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [mul_neg, Finset.sum_neg_distrib]
      linarith)
  let c' : Finset ι → Finset ι → ℝ := fun x y => v (x, y) + v (y, x)
  have c's : ∀ x y, c' x y = c' y x := fun x y => add_comm _ _
  have c'0 : ∀ x y, 0 ≤ c' x y := fun x y => add_nonneg (v0 _) (v0 _)
  have cutc' : ∀ T : Finset (Finset ι), cut c' T = ∑ e, |ind T e.1 - ind T e.2| * v e := by
    intro T
    have h1 := tv_ind c's T
    have h2 : tv c' (ind T) = 2 * ∑ e, |ind T e.1 - ind T e.2| * v e := by
      rw [two_mul, Fintype.sum_prod_type]
      nth_rewrite 2 [Finset.sum_comm]
      rw [tv, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [c']
      rw [abs_sub_comm (ind T y)]; ring
    linarith
  -- the new graph
  let N' : Network P :=
    { V := N.V ⊕ Finset ι
      w := fun a b => push φ (wout N.w K) a b + push Sum.inr c' a b
      w_symm := fun a b => by rw [push_symm φ woutS, push_symm Sum.inr c's]
      w_nonneg := fun a b => add_nonneg (push_nonneg φ wout0 a b) (push_nonneg Sum.inr c'0 a b)
      term := fun p => φ (N.term p)
      term_inj := by
        intro p q hpq
        by_cases p1 : N.term p ∈ K <;> by_cases q1 : N.term q ∈ K
        · simp only [φin _ p1, φin _ q1, Sum.inr.injEq] at hpq
          rcases inK p p1 with h | h <;> rcases inK q q1 with h' | h'
          · rw [h, h']
          · rw [h, h', labA, labB] at hpq; exact absurd hpq hne
          · rw [h, h', labA, labB] at hpq; exact absurd hpq.symm hne
          · rw [h, h']
        · simp [φin _ p1, φout _ q1] at hpq
        · simp [φout _ p1, φin _ q1] at hpq
        · simp only [φout _ p1, φout _ q1, Sum.inl.injEq] at hpq
          exact N.term_inj hpq }
  have cutN' : ∀ U', cut N'.w U' = cut (wout N.w K) (dn U') + cut c' (tr U') := by
    intro U'
    change cut (fun a b => push φ (wout N.w K) a b + push Sum.inr c' a b) U' = _
    rw [cut_add, cut_push, cut_push]
  have dn_term : ∀ U' p, N.term p ∈ dn U' ↔ N'.term p ∈ U' := fun U' p => by
    simp only [dn, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  -- regions without A, B: the old minimal cut avoids K, and K can be pulled out of a new cut
  have hY : ∀ Y : Finset P, A ∉ Y → B ∉ Y → N'.S Y = N.S Y := by
    intro Y hA hB
    refine le_antisymm ?_ (N'.le_S fun U' hU' => ?_)
    swap
    · have tA : univ ∉ tr U' := fun h => hA <| (hU' A).1 (by
        change φ (N.term A) ∈ U'
        rw [φin _ aK, labA]; simpa [tr] using h)
      have tB : ∅ ∉ tr U' := fun h => hB <| (hU' B).1 (by
        change φ (N.term B) ∈ U'
        rw [φin _ bK, labB]; simpa [tr] using h)
      have i1 : N.IsCut Y (dn U' \ K) := fun p => by
        rw [Finset.mem_sdiff, dn_term, hU' p, hK p]
        constructor
        · exact fun h => h.1
        · intro h
          refine ⟨h, fun h' => ?_⟩
          rcases Finset.mem_insert.1 h' with h' | h'
          · exact hA (h' ▸ h)
          · exact hB (Finset.mem_singleton.1 h' ▸ h)
      have p1 := N.S_le i1
      have p0 : cut (win N.w K) (dn U' \ K) = 0 :=
        Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v _ => by
          simp [win, (Finset.mem_sdiff.1 hu).2]
      have p2 := tv_wout (h := ind (dn U' \ K)) (O := ind (dn U')) (δ := ind (tr U')) K lab hs h0
        (fun v hv => by simp [ind, hv]) (fun v hv => by
          have : ind (dn U' \ K) v = 0 := by simp [ind, hv]
          rw [this, zero_sub, abs_neg, abs_of_nonneg (ind_nonneg _ _)]
          simp only [ind, dn_in U' v hv, le_refl])
      rw [tv_ind woutS, tv_ind woutS] at p2
      have p3 := hv (.inr (.inl ⟨tr U', tA, tB⟩))
      dsimp only at p3
      rw [← cutc'] at p3
      rw [cut_split K, p0] at p1
      rw [cutN']
      change _ ≤ _ + 2 * ∑ x, W x * ind (tr U') x at p2
      linarith
    obtain ⟨M, hM, hMS⟩ := N.exists_S Y
    have i1 : N.IsCut Y (M \ K) := fun p => by
      rw [Finset.mem_sdiff, hM p, hK p]
      constructor
      · exact fun h => h.1
      · intro h
        refine ⟨h, fun h' => ?_⟩
        rcases Finset.mem_insert.1 h' with h' | h'
        · exact hA (h' ▸ h)
        · exact hB (Finset.mem_singleton.1 h' ▸ h)
    have i2 : N.IsCut {A, B} (K \ M) := fun p => by
      rw [Finset.mem_sdiff, hM p, hK p]
      constructor
      · exact fun h => h.1
      · intro h
        refine ⟨h, fun h' => ?_⟩
        rcases Finset.mem_insert.1 h with h | h
        · exact hA (h ▸ h')
        · exact hB (Finset.mem_singleton.1 h ▸ h')
    have p1 := posimod hs h0 M K
    have p2 := N.S_le i2
    have hdn : dn ((M \ K).image Sum.inl) = M \ K := by
      ext v
      by_cases hv : v ∈ K
      · simp [dn, φin v hv, hv]
      · simp [dn, φout v hv, hv]
    have htr : tr ((M \ K).image Sum.inl) = ∅ := by
      ext q; simp [tr]
    have i3 : N'.IsCut Y ((M \ K).image Sum.inl) := fun p => by
      rw [← dn_term, hdn]; exact i1 p
    have p3 := N'.S_le i3
    rw [cutN', hdn, htr] at p3
    have p4 := cut_split (w := N.w) K (M \ K)
    have p5 := cut_nonneg win0 (M \ K)
    have p6 : cut c' ∅ = 0 := by simp [cut]
    linarith
  refine ⟨N', fun i => ?_, fun Z hZ => ?_, hY, ?_⟩
  · -- the regions A X_i
    let U' : Finset (N.V ⊕ Finset ι) := univ.filter fun s => match s with
      | .inl v => v ∈ U i
      | .inr q => q ∈ HH i
    have hdn : dn U' = U i := by
      ext v
      by_cases hv : v ∈ K
      · simp [dn, U', φin v hv, hlab]
      · simp [dn, U', φout v hv]
    have htr : tr U' = HH i := by ext q; simp [tr, U']
    have i1 : N'.IsCut (insert A (X i)) U' := fun p => by
      rw [← dn_term, hdn]; exact hU i p
    have p1 := N'.S_le i1
    rw [cutN', hdn, htr] at p1
    have p2 := hv (.inr (.inr i))
    simp only [neg_mul, Finset.sum_neg_distrib] at p2
    rw [← cutc'] at p2
    have p3 := cut_split (w := N.w) K (U i)
    have p4 : cut (win N.w K) (U i) = cut c (HH i) := by
      have h1 := tv_ind winS (U i)
      have h2 := tv_ind (push_symm lab winS) (HH i)
      rw [tv_push, tv_congr_win N.w K (h' := ind (U i)) (fun v _ => by simp only [ind, hlab])] at h2
      change _ = 2 * cut c (HH i) at h2
      linarith
    rw [p4, hUS i] at p3
    linarith
  · refine N'.le_S fun U' hU' => ?_
    rw [cutN']
    have := hv (.inl ⟨(Z, U'), hZ, hU'⟩)
    dsimp only at this
    rw [← cutc'] at this
    linarith
  · rw [← N'.S_compl, ← N.S_compl]
    exact hY _ (by simp) (by simp)
end
end QGL
