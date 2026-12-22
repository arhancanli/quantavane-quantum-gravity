import QGDGraph
import QGWImprove

/-! # Theorem E, part 1: one small step that keeps ALL regions without `A`, `B`

`K` is the smallest min cut of `AB`. The weights inside `K` are moved only a small part `d` of the
way to the weights of Theorem D. A set of labels without `A`, `B` then still costs at least its
boundary weight (Lemma S), and the regions `A X`, `A Z` move by the part `d` of `g`. -/

namespace QGE
open Finset QG QGC QGD

section
variable {P : Type} [DecidableEq P]

/-- **One step.** Setting of `QGD.theoremD_graph`. For some `0 < d ≤ 1` there is a graph `N'` with
`S'(A X_i) ≤ S(A X_i) - d g`, `S'(A Z) ≥ S(A Z) - d g` for `Z` in the two chains, and
`S'(Y) = S(Y)` for ALL regions `Y` without `A`, `B`. -/
theorem stepE [Fintype P] (N : Network P) (A B : P) (hAB : A ≠ B)
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (X : ι → Finset P) (hX : ∀ i, A ∉ X i ∧ B ∉ X i)
    (F₁ F₂ : Finset (Finset P)) (c₁ : IsChain (· ⊆ ·) (F₁ : Set (Finset P)))
    (c₂ : IsChain (· ⊆ ·) (F₂ : Set (Finset P))) (hF₁ : ∀ Z ∈ F₁, B ∉ Z) (hF₂ : ∀ Z ∈ F₂, B ∉ Z) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∃ N' : Network P,
      (∀ i, N'.S (insert A (X i)) ≤ N.S (insert A (X i)) - d * (N.I A B / 2)) ∧
      (∀ Z ∈ F₁ ∪ F₂, N.S (insert A Z) - d * (N.I A B / 2) ≤ N'.S (insert A Z)) ∧
      ∀ Y : Finset P, A ∉ Y → B ∉ Y → N'.S Y = N.S Y := by
  classical
  -- `K` = a min cut of `AB` with no smaller one inside it
  obtain ⟨K₀, hK₀, hKS₀⟩ := N.exists_S {A, B}
  obtain ⟨K, -, hK, hKS, hsm⟩ := QGW.smallest N {A, B} K₀ hK₀ hKS₀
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
      2 * ((∑ r, y r) * 0) ≤ tv c ψ
        + 2 * ∑ x, W x * |ψ x - ∑ r, y r * ind (tr r.1.2) x|
        + 2 * ∑ r, y r * -(N.S (insert A r.1.1) - cut (wout N.w K) (dn r.1.2)) := by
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
    simp only [mul_zero, mul_neg, mul_sub, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
    linarith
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
    (ι := R F₁ ⊕ (R F₂ ⊕ ι)) (κ := Finset ι × Finset ι)
    (fun s e => match s with
      | .inl r => |ind (tr r.1.2) e.1 - ind (tr r.1.2) e.2|
      | .inr (.inl r) => |ind (tr r.1.2) e.1 - ind (tr r.1.2) e.2|
      | .inr (.inr i) => - |ind (HH i) e.1 - ind (HH i) e.2|)
    (fun s => match s with
      | .inl r => N.S (insert A r.1.1) - cut (wout N.w K) (dn r.1.2) - N.I A B / 2
      | .inr (.inl r) => N.S (insert A r.1.1) - cut (wout N.w K) (dn r.1.2) - N.I A B / 2
      | .inr (.inr i) => - (cut c (HH i) - N.I A B / 2)) (by
      intro y y0 hy
      have key := dualC c (push_nonneg lab win0) (push_symm lab winS) W (WL_nonneg K lab h0)
        (N.I A B / 2) (N.S {A}) (N.S {B}) 0 0
        (fun r : R F₁ => tr r.1.2) (fun r : R F₂ => tr r.1.2) (hT F₁ hF₁) (hT F₂ hF₂)
        (fun r => -(N.S (insert A r.1.1) - cut (wout N.w K) (dn r.1.2)))
        (fun r => -(N.S (insert A r.1.1) - cut (wout N.w K) (dn r.1.2)))
        (F F₁ c₁ hF₁) (F F₂ c₂ hF₂) FA FB hg
        (fun r => y (.inl r)) (fun _ => y0 _) (fun r => y (.inr (.inl r))) (fun _ => y0 _)
        (fun i => y (.inr (.inr i))) (fun _ => y0 _) (by
          intro x x'
          have := hy (x, x')
          rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at this
          simp only [mul_neg, Finset.sum_neg_distrib] at this
          linarith)
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [zero_sub, neg_neg] at key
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
  -- Lemma S: for a small step `d` a set of labels without `A`, `B` still costs at least its
  -- boundary weight, because `K` is the smallest min cut
  let In : Finset (Finset ι) → Finset N.V := fun T => univ.filter fun v => v ∈ K ∧ lab v ∈ T
  have cwin : ∀ T, cut (win N.w K) (In T) = cut c T := fun T => by
    have h1 := tv_ind winS (In T)
    have h2 := tv_ind (push_symm lab winS) T
    rw [tv_push, tv_congr_win N.w K (h' := ind (In T)) (fun v hv => by simp [ind, In, hv])] at h2
    change _ = 2 * cut c T at h2
    linarith
  have cout : ∀ T, cut (wout N.w K) (In T) = ∑ x, W x * ind T x := fun T => by
    change _ = ∑ x, WL N.w K lab x * ind T x
    rw [WL_sum, cut_if]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases a1 : u ∈ K <;> by_cases a2 : v ∈ K <;> by_cases a3 : lab u ∈ T <;>
      simp [In, wout, ind, a1, a2, a3]
  have cnn : ∀ T, 0 ≤ cut c T := fun T => cut_nonneg (push_nonneg lab win0) T
  have c'nn : ∀ T, 0 ≤ cut c' T := fun T => cut_nonneg c'0 T
  have strict : ∀ T : Finset (Finset ι), univ ∉ T → ∅ ∉ T →
      (cut c T = 0 ∧ ∑ x, W x * ind T x = 0) ∨ ∑ x, W x * ind T x < cut c T := by
    intro T t1 t2
    by_cases e : In Tᶜ = K
    · left
      have e0 : In T = ∅ := by
        ext v
        simp only [In, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_and]
        intro hv k
        have : v ∈ In Tᶜ := e ▸ hv
        simp [In, k] at this
      rw [← cwin, ← cout, e0]
      exact ⟨by simp [cut], by simp [cut]⟩
    · right
      have i1 : N.IsCut {A, B} (In Tᶜ) := fun p => by
        by_cases h1 : p = A
        · subst h1; simp [In, aK, labA, t1]
        · by_cases h2 : p = B
          · subst h2; simp [In, bK, labB, t2]
          · simp [In, tK p h1 h2, h1, h2]
      have i2 := hsm (In Tᶜ) (fun v hv => (Finset.mem_filter.1 hv).2.1) i1 e
      rw [cut_split K (In Tᶜ), cwin, cout, cut_compl (push_symm lab winS), ← KW] at i2
      have i3 : ∑ x, W x * ind Tᶜ x = ∑ x, W x - ∑ x, W x * ind T x := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases k : x ∈ T <;> simp [ind, k]
      change _ < cut c T + _ at i2
      linarith
  obtain ⟨d₀, d0pos, hd₀⟩ := QGW.small
    (ι := {T : Finset (Finset ι) // univ ∉ T ∧ ∅ ∉ T})
    (fun T => cut c T.1 - ∑ x, W x * ind T.1 x) (fun T => cut c T.1) (fun T => cnn _)
  let d : ℝ := min d₀ 1
  have dpos : 0 < d := lt_min d0pos one_pos
  have d1 : d ≤ 1 := min_le_right _ _
  have lemS : ∀ T : Finset (Finset ι), univ ∉ T → ∅ ∉ T →
      ∑ x, W x * ind T x ≤ (1 - d) * cut c T + d * cut c' T := by
    intro T t1 t2
    have k0 := mul_nonneg dpos.le (c'nn T)
    rcases strict T t1 t2 with ⟨k1, k2⟩ | k
    · rw [k1, k2]; linarith
    · have k1 := hd₀ ⟨T, t1, t2⟩ (by dsimp only; linarith)
      have k2 := mul_le_mul_of_nonneg_right (min_le_left d₀ 1) (cnn T)
      dsimp only at k1
      change d * cut c T ≤ _ at k2
      linarith
  let cd : Finset ι → Finset ι → ℝ := fun x y => (1 - d) * c x y + d * c' x y
  have cds : ∀ x y, cd x y = cd y x := fun x y => by
    simp only [cd]; rw [c's x y, show c x y = c y x from push_symm lab winS x y]
  have cd0 : ∀ x y, 0 ≤ cd x y := fun x y => add_nonneg
    (mul_nonneg (by linarith) (push_nonneg lab win0 x y)) (mul_nonneg dpos.le (c'0 x y))
  have cutcd : ∀ T, cut cd T = (1 - d) * cut c T + d * cut c' T := fun T => by
    simp only [cut, cd, Finset.sum_add_distrib, Finset.mul_sum]
  -- the new graph
  let N' : Network P :=
    { V := N.V ⊕ Finset ι
      w := fun a b => push φ (wout N.w K) a b + push Sum.inr cd a b
      w_symm := fun a b => by rw [push_symm φ woutS, push_symm Sum.inr cds]
      w_nonneg := fun a b => add_nonneg (push_nonneg φ wout0 a b) (push_nonneg Sum.inr cd0 a b)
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
  have cutN' : ∀ U', cut N'.w U' = cut (wout N.w K) (dn U') + cut cd (tr U') := by
    intro U'
    change cut (fun a b => push φ (wout N.w K) a b + push Sum.inr cd a b) U' = _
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
      have p3 := lemS (tr U') tA tB
      rw [cut_split K, p0] at p1
      rw [cutN', cutcd]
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
    have p6 : cut cd ∅ = 0 := by simp [cut]
    linarith
  refine ⟨d, dpos, d1, N', fun i => ?_, fun Z hZ => ?_, hY⟩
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
    rw [cutN', hdn, htr, cutcd] at p1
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
    have p5 := mul_le_mul_of_nonneg_left (show cut c' (HH i) ≤ cut c (HH i) - N.I A B / 2 by linarith)
      dpos.le
    linarith
  · -- the regions A Z: mean of an old and a new bound
    refine N'.le_S fun U' hU' => ?_
    rw [cutN', cutcd]
    have q1 : N.S (insert A Z) ≤ cut (wout N.w K) (dn U') + cut c (tr U') := by
      have i1 : N.IsCut (insert A Z) (dn U') := fun p => (dn_term U' p).trans (hU' p)
      have p1 := N.S_le i1
      have p4 : cut (win N.w K) (dn U') = cut c (tr U') := by
        have h1 := tv_ind winS (dn U')
        have h2 := tv_ind (push_symm lab winS) (tr U')
        rw [tv_push, tv_congr_win N.w K (h' := ind (dn U'))
          (fun v hv => by simp only [ind, dn_in U' v hv])] at h2
        change _ = 2 * cut c (tr U') at h2
        linarith
      rw [cut_split K, p4] at p1
      linarith
    have q2 : N.S (insert A Z) - cut (wout N.w K) (dn U') - N.I A B / 2 ≤ cut c' (tr U') := by
      rcases Finset.mem_union.1 hZ with k | k
      · have := hv (.inl ⟨(Z, U'), k, hU'⟩)
        dsimp only at this
        rwa [← cutc'] at this
      · have := hv (.inr (.inl ⟨(Z, U'), k, hU'⟩))
        dsimp only at this
        rwa [← cutc'] at this
    have q3 := mul_le_mul_of_nonneg_left q1 (show 0 ≤ 1 - d by linarith)
    have q4 := mul_le_mul_of_nonneg_left q2 dpos.le
    linarith
end
end QGE
