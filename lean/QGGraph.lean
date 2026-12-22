import QGLocal

/-! # Cutting and gluing: from the graph to the cube and back -/

namespace QG
open Finset

section
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Edges inside `K`. -/
def win (w : V → V → ℝ) (K : Finset V) (u v : V) : ℝ := if u ∈ K ∧ v ∈ K then w u v else 0
/-- All other edges. -/
def wout (w : V → V → ℝ) (K : Finset V) (u v : V) : ℝ := if u ∈ K ∧ v ∈ K then 0 else w u v
/-- Boundary weight of `K` at the label `x`. -/
def WW (w : V → V → ℝ) (K : Finset V) (lab : V → Q) (x : Q) : ℝ :=
  ∑ u, if u ∈ K ∧ lab u = x then ∑ v, (if v ∉ K then w u v else 0) else 0

variable {w : V → V → ℝ} (K : Finset V) (lab : V → Q)

theorem cut_split (U : Finset V) : cut w U = cut (win w K) U + cut (wout w K) U := by
  rw [← cut_add]
  congr 1
  funext u v
  unfold win wout
  split_ifs <;> simp

theorem WW_nonneg (h0 : ∀ u v, 0 ≤ w u v) (x : Q) : 0 ≤ WW w K lab x := by
  refine Finset.sum_nonneg fun u _ => ?_
  split_ifs
  · refine Finset.sum_nonneg fun v _ => ?_
    split_ifs <;> simp [h0]
  · exact le_rfl

theorem WW_sum (t : Q → ℝ) : ∑ x, WW w K lab x * t x
    = ∑ u, ∑ v, if u ∈ K ∧ v ∉ K then w u v * t (lab u) else 0 := by
  simp only [WW, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single (lab u)]
  · by_cases hu : u ∈ K
    · simp only [hu, true_and, if_true, Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
    · simp [hu]
  · intro x _ hx
    rw [if_neg (fun h => hx h.2.symm), zero_mul]
  · simp

theorem cut_win {C : Finset V} {S : Finset Q} (hC : ∀ v ∈ K, (v ∈ C ↔ lab v ∈ S)) :
    cut (win w K) C = cut (push lab (win w K)) S := by
  rw [cut_push, cut_if, cut_if]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases hu : u ∈ K <;> by_cases hv : v ∈ K
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hC u hu, hC v hv]
  · simp [win, hv]
  · simp [win, hu]
  · simp [win, hu]

/-- Changing a cut inside `K` changes the outside cost by at most the boundary weight. -/
theorem out_le (hs : ∀ u v, w u v = w v u) (h0 : ∀ u v, 0 ≤ w u v) {C D : Finset V}
    {S T : Finset Q} (hout : ∀ v, v ∉ K → (v ∈ C ↔ v ∈ D))
    (hC : ∀ v ∈ K, (v ∈ C ↔ lab v ∈ S)) (hD : ∀ v ∈ K, (v ∈ D ↔ lab v ∈ T)) :
    cut (wout w K) C ≤ cut (wout w K) D + ∑ x, WW w K lab x * |ind S x - ind T x| := by
  have e1 : ∑ x, WW w K lab x * |ind S x - ind T x|
      = (∑ u, ∑ v, if u ∈ K ∧ v ∉ K ∧ u ∈ C ∧ u ∉ D then w u v else 0)
        + ∑ u, ∑ v, if v ∈ K ∧ u ∉ K ∧ v ∉ C ∧ v ∈ D then w u v else 0 := by
    rw [WW_sum, Finset.sum_comm (f := fun u v => if v ∈ K ∧ u ∉ K ∧ v ∉ C ∧ v ∈ D
      then w u v else 0), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hu : u ∈ K
    · by_cases hv : v ∈ K
      · simp [hv]
      · have a := hC u hu
        have b := hD u hu
        by_cases c : lab u ∈ S <;> by_cases d : lab u ∈ T <;>
          simp [hu, hv, a, b, c, d, ind, hs v u]
    · simp [hu]
  rw [e1, cut_if, cut_if, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have hw := h0 u v
  unfold wout
  by_cases hu : u ∈ K <;> by_cases hv : v ∈ K
  · simp [hu, hv]
  · have := hout v hv
    by_cases a : u ∈ C <;> by_cases b : v ∈ D <;> by_cases c : u ∈ D <;>
      simp [hu, hv, this, a, b, c, hw]
  · have := hout u hu
    by_cases a : v ∈ C <;> by_cases b : u ∈ D <;> by_cases c : v ∈ D <;>
      simp [hu, hv, this, a, b, c, hw]
  · have h1 := hout u hu
    have h2 := hout v hv
    simp [hu, hv, h1, h2]

theorem posimod (hs : ∀ u v, w u v = w v u) (h0 : ∀ u v, 0 ≤ w u v) (M K : Finset V) :
    cut w (M \ K) + cut w (K \ M) ≤ cut w M + cut w K := by
  have sw : ∀ U : Finset V, cut w U = ∑ u, ∑ v, if v ∈ U ∧ u ∉ U then w u v else 0 := by
    intro U
    rw [cut_if, Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [hs v u]
  rw [cut_if w (M \ K), sw (K \ M), cut_if w M, sw K, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have hw := h0 u v
  by_cases a : u ∈ M <;> by_cases b : v ∈ M <;> by_cases c : u ∈ K <;> by_cases d : v ∈ K <;>
    simp [a, b, c, d, hw]
end

section
variable {P : Type} [DecidableEq P]

theorem Network.S_compl_le [Fintype P] (N : Network P) (X : Finset P) : N.S Xᶜ ≤ N.S X := by
  obtain ⟨U, hU, e⟩ := N.exists_S X
  rw [← e, ← cut_compl N.w_symm]
  exact N.S_le fun p => by simp [hU p]

theorem Network.S_compl [Fintype P] (N : Network P) (X : Finset P) : N.S Xᶜ = N.S X :=
  le_antisymm (N.S_compl_le X) (by simpa using N.S_compl_le Xᶜ)

/-- Subadditivity: `I(A:B) ≥ 0`. -/
theorem Network.I_nonneg (N : Network P) (A B : P) : 0 ≤ N.I A B := by
  obtain ⟨U, hU, e⟩ := N.exists_S {A}
  obtain ⟨V, hV, f⟩ := N.exists_S {B}
  have h1 : N.S {A, B} ≤ cut N.w (U ∪ V) := N.S_le fun p => by simp [hU p, hV p]
  have h2 : cut N.w (U ∪ V) ≤ cut N.w U + cut N.w V := by
    rw [cut_if, cut_if, cut_if, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have hw := N.w_nonneg u v
    by_cases a : u ∈ U <;> by_cases b : v ∈ U <;> by_cases c : u ∈ V <;> by_cases d : v ∈ V <;>
      simp [a, b, c, d, hw]
  unfold Network.I
  linarith

/-- **Theorem A.** `N` is a finite weighted graph with parties `P`, `A ≠ B` two parties, and
`X 0, X 1, X 2` three regions containing neither. With `g = I(A:B)/2` there is a graph `N'` with
the same parties whose entropies satisfy: `S'(A X_i) ≤ S(A X_i) - g`; `S'(A Z) ≥ S(A Z) - g` for all
`Z`; `S'(Y) = S(Y)` for all `Y`; `S'(AB) = S(AB)` (`Z`, `Y` run over the regions without `A`, `B`). -/
theorem theoremA [Fintype P] (N : Network P) (A B : P) (hAB : A ≠ B)
    (X : Fin 3 → Finset P) (hX : ∀ i, A ∉ X i ∧ B ∉ X i) :
    ∃ N' : Network P,
      (∀ i, N'.S (insert A (X i)) ≤ N.S (insert A (X i)) - N.I A B / 2) ∧
      (∀ Z : Finset P, A ∉ Z → B ∉ Z → N.S (insert A Z) - N.I A B / 2 ≤ N'.S (insert A Z)) ∧
      (∀ Y : Finset P, A ∉ Y → B ∉ Y → N'.S Y = N.S Y) ∧
      N'.S {A, B} = N.S {A, B} := by
  classical
  obtain ⟨K, hK, hKS⟩ := N.exists_S {A, B}
  choose U hU hUS using fun i => N.exists_S (insert A (X i))
  let lab : N.V → Q := fun v => (decide (v ∈ U 0), decide (v ∈ U 1), decide (v ∈ U 2))
  have hlab : ∀ i v, lab v ∈ H i ↔ v ∈ U i := by
    intro i v
    fin_cases i <;> simp [mem_H, bit, lab]
  have aK : N.term A ∈ K := (hK A).2 (by simp)
  have bK : N.term B ∈ K := (hK B).2 (by simp)
  have tK : ∀ p, p ≠ A → p ≠ B → N.term p ∉ K := fun p h1 h2 h => by
    have := (hK p).1 h
    simp [h1, h2] at this
  have aU : ∀ i, N.term A ∈ U i := fun i => (hU i A).2 (by simp)
  have bU : ∀ i, N.term B ∉ U i := fun i h => by
    have := (hU i B).1 h
    simp [hAB.symm, (hX i).2] at this
  have labA : lab (N.term A) = qA := by simp [lab, qA, aU]
  have labB : lab (N.term B) = qB := by simp [lab, qB, bU]
  have hs := N.w_symm
  have h0 := N.w_nonneg
  let c : Q → Q → ℝ := push lab (win N.w K)
  let W : Q → ℝ := WW N.w K lab
  have win0 : ∀ u v, 0 ≤ win N.w K u v := fun u v => by unfold win; split_ifs <;> simp [h0]
  have winS : ∀ u v, win N.w K u v = win N.w K v u := fun u v => by
    unfold win; rw [hs u v]; simp only [and_comm]
  have wout0 : ∀ u v, 0 ≤ wout N.w K u v := fun u v => by unfold wout; split_ifs <;> simp [h0]
  have woutS : ∀ u v, wout N.w K u v = wout N.w K v u := fun u v => by
    unfold wout; rw [hs u v]; simp only [and_comm]
  have wout_empty : cut (wout N.w K) ∅ = 0 := by simp [cut]
  -- the bound on g
  have KW : ∑ x, W x = cut N.w K := by
    have := WW_sum (w := N.w) K lab (fun _ => 1)
    simp only [mul_one] at this
    rw [this, cut_if]
  have inK : ∀ S : Finset Q, cut N.w (univ.filter fun v => v ∈ K ∧ lab v ∈ S)
      ≤ cut c S + ∑ x, W x * ind S x := by
    intro S
    have hC : ∀ v ∈ K, (v ∈ (univ.filter fun v => v ∈ K ∧ lab v ∈ S) ↔ lab v ∈ S) := fun v hv => by
      simp [hv]
    rw [cut_split K, cut_win K lab hC]
    have := out_le (D := ∅) (T := ∅) K lab hs h0 (fun v hv => by simp [hv]) hC (by simp)
    rw [wout_empty] at this
    have e : ∑ x, WW N.w K lab x * |ind S x - ind ∅ x| = ∑ x, W x * ind S x :=
      Finset.sum_congr rfl fun x _ => by
        rw [show ind (∅ : Finset Q) x = 0 by simp [ind], sub_zero, abs_of_nonneg (ind_nonneg _ _)]
    rw [e] at this
    change cut c S + _ ≤ _
    linarith
  have hg : ∀ V V' : Finset Q, qA ∈ V → qB ∉ V → qA ∈ V' → qB ∉ V' →
      2 * (N.I A B / 2) ≤ (cut c V + ∑ x, W x * |ind V x - ind {qA} x|)
        + (cut c V' + ∑ x, W x * |ind V' x - ind ({qB}ᶜ) x|)
        - ∑ x, W x * ind ({qA, qB}ᶜ) x := by
    intro V V' a1 a2 b1 b2
    have i1 : N.IsCut {A} (univ.filter fun v => v ∈ K ∧ lab v ∈ V) := fun p => by
      by_cases h1 : p = A
      · subst h1; simp [aK, labA, a1]
      · by_cases h2 : p = B
        · subst h2; simp [labB, a2, h1]
        · simp [tK p h1 h2, h1]
    have i2 : N.IsCut {B} (univ.filter fun v => v ∈ K ∧ lab v ∈ V'ᶜ) := fun p => by
      by_cases h1 : p = A
      · subst h1; simp [labA, b1, hAB]
      · by_cases h2 : p = B
        · subst h2; simp [bK, labB, b2]
        · simp [tK p h1 h2, h2]
    have s1 := (N.S_le i1).trans (inK V)
    have s2 := (N.S_le i2).trans (inK V'ᶜ)
    rw [cut_compl (push_symm lab winS)] at s2
    have s3 : ∑ x, W x * ind V x + ∑ x, W x * ind V'ᶜ x - ∑ x, W x
        ≤ ∑ x, W x * |ind V x - ind {qA} x| + ∑ x, W x * |ind V' x - ind ({qB}ᶜ) x|
        - ∑ x, W x * ind ({qA, qB}ᶜ) x := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      have hw : 0 ≤ W x := WW_nonneg K lab h0 x
      have hne : qA ≠ qB := by decide
      by_cases h1 : x = qA
      · subst h1; simp [ind, a1, b1, hne]
      · by_cases h2 : x = qB
        · subst h2; simp [ind, a2, b2, hne.symm]
        · by_cases h3 : x ∈ V <;> by_cases h4 : x ∈ V' <;> simp [ind, h1, h2, h3, h4]
    unfold Network.I
    rw [← hKS, ← KW]
    linarith
  obtain ⟨c', c's, c'0, C1, C2, C3⟩ := cube_lemma c (push_nonneg lab win0) W (WW_nonneg K lab h0)
    (N.I A B / 2) hg
  -- the new graph
  let φ : N.V → N.V ⊕ Q := fun v => if v ∈ K then Sum.inr (lab v) else Sum.inl v
  have φin : ∀ v, v ∈ K → φ v = Sum.inr (lab v) := fun v h => by simp [φ, h]
  have φout : ∀ v, v ∉ K → φ v = Sum.inl v := fun v h => by simp [φ, h]
  let N' : Network P :=
    { V := N.V ⊕ Q
      w := fun a b => push φ (wout N.w K) a b + push Sum.inr c' a b
      w_symm := fun a b => by rw [push_symm φ woutS, push_symm Sum.inr c's]
      w_nonneg := fun a b => add_nonneg (push_nonneg φ wout0 a b) (push_nonneg Sum.inr c'0 a b)
      term := fun p => φ (N.term p)
      term_inj := by
        have hne : qA ≠ qB := by decide
        intro p q hpq
        by_cases p1 : p = A
        · subst p1
          by_cases q1 : q = p
          · exact q1.symm
          · by_cases q2 : q = B
            · subst q2
              simp only [φin _ aK, φin _ bK, labA, labB, Sum.inr.injEq] at hpq
              exact absurd hpq hne
            · simp [φin _ aK, φout _ (tK q q1 q2)] at hpq
        · by_cases p2 : p = B
          · subst p2
            by_cases q1 : q = A
            · subst q1
              simp only [φin _ aK, φin _ bK, labA, labB, Sum.inr.injEq] at hpq
              exact absurd hpq.symm hne
            · by_cases q2 : q = p
              · exact q2.symm
              · simp [φin _ bK, φout _ (tK q q1 q2)] at hpq
          · by_cases q1 : q = A
            · subst q1; simp [φin _ aK, φout _ (tK p p1 p2)] at hpq
            · by_cases q2 : q = B
              · subst q2; simp [φin _ bK, φout _ (tK p p1 p2)] at hpq
              · simp only [φout _ (tK p p1 p2), φout _ (tK q q1 q2), Sum.inl.injEq] at hpq
                exact N.term_inj hpq }
  let dn : Finset (N.V ⊕ Q) → Finset N.V := fun U' => univ.filter fun v => φ v ∈ U'
  let tr : Finset (N.V ⊕ Q) → Finset Q := fun U' => univ.filter fun q => Sum.inr q ∈ U'
  have cutN' : ∀ U', cut N'.w U' = cut (wout N.w K) (dn U') + cut c' (tr U') := by
    intro U'
    change cut (fun a b => push φ (wout N.w K) a b + push Sum.inr c' a b) U' = _
    rw [cut_add, cut_push, cut_push]
  have dn_in : ∀ U', ∀ v ∈ K, (v ∈ dn U' ↔ lab v ∈ tr U') := fun U' v hv => by
    simp [dn, tr, φin v hv]
  have dn_term : ∀ U' p, N.term p ∈ dn U' ↔ N'.term p ∈ U' := fun U' p => by
    simp only [dn, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  -- equality on regions without A, B
  have hY : ∀ Y : Finset P, A ∉ Y → B ∉ Y → N'.S Y = N.S Y := by
    intro Y hA hB
    apply le_antisymm
    · obtain ⟨M, hM, hMS⟩ := N.exists_S Y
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
    · refine N'.le_S fun U' hU' => ?_
      have tA : qA ∉ tr U' := fun h => by
        have := (hU' A).1 (by
          change φ (N.term A) ∈ U'
          rw [φin _ aK, labA]; simpa [tr] using h)
        exact hA this
      have tB : qB ∉ tr U' := fun h => by
        have := (hU' B).1 (by
          change φ (N.term B) ∈ U'
          rw [φin _ bK, labB]; simpa [tr] using h)
        exact hB this
      have i1 : N.IsCut Y (dn U' \ K) := fun p => by
        rw [Finset.mem_sdiff, dn_term, hU' p, hK p]
        constructor
        · exact fun h => h.1
        · intro h
          refine ⟨h, fun h' => ?_⟩
          rcases Finset.mem_insert.1 h' with h' | h'
          · exact hA (h' ▸ h)
          · exact hB (Finset.mem_singleton.1 h' ▸ h)
      have hC : ∀ v ∈ K, (v ∈ dn U' \ K ↔ lab v ∈ (∅ : Finset Q)) := fun v hv => by simp [hv]
      have p1 := N.S_le i1
      rw [cut_split K, cut_win K lab hC] at p1
      have p2 := out_le K lab hs h0 (fun v hv => by simp [hv]) hC (dn_in U')
      have p3 := C2 (tr U') tA tB
      have e : ∑ x, WW N.w K lab x * |ind ∅ x - ind (tr U') x| = ∑ x, W x * ind (tr U') x :=
        Finset.sum_congr rfl fun x _ => by
          rw [show ind (∅ : Finset Q) x = 0 by simp [ind], zero_sub, abs_neg,
            abs_of_nonneg (ind_nonneg _ _)]
      have p6 : cut (push lab (win N.w K)) ∅ = 0 := by simp [cut]
      rw [cutN']
      linarith
  refine ⟨N', fun i => ?_, fun Z hA hB => ?_, hY, ?_⟩
  · -- the three tight regions
    let U' : Finset (N.V ⊕ Q) := univ.filter fun s => match s with
      | .inl v => v ∈ U i
      | .inr q => q ∈ H i
    have hdn : dn U' = U i := by
      ext v
      by_cases hv : v ∈ K
      · simp [dn, U', φin v hv, hlab]
      · simp [dn, U', φout v hv]
    have htr : tr U' = H i := by ext q; simp [tr, U']
    have i1 : N'.IsCut (insert A (X i)) U' := fun p => by
      rw [← dn_term, hdn]; exact hU i p
    have p1 := N'.S_le i1
    rw [cutN', hdn, htr] at p1
    have p2 := C3 i
    have p3 := cut_split (w := N.w) K (U i)
    rw [cut_win K lab (S := H i) (fun v _ => (hlab i v).symm), hUS i] at p3
    change _ = cut c (H i) + _ at p3
    linarith
  · -- all regions A Z
    refine N'.le_S fun U' hU' => ?_
    have tA : qA ∈ tr U' := by
      have := (hU' A).2 (by simp)
      change φ (N.term A) ∈ U' at this
      rw [φin _ aK, labA] at this
      simpa [tr] using this
    have tB : qB ∉ tr U' := fun h => by
      have := (hU' B).1 (by
        change φ (N.term B) ∈ U'
        rw [φin _ bK, labB]; simpa [tr] using h)
      simp [hAB.symm, hB] at this
    obtain ⟨V, a1, a2, a3⟩ := C1 (tr U') tA tB
    let C : Finset N.V := univ.filter fun v => (v ∈ K ∧ lab v ∈ V) ∨ (v ∉ K ∧ v ∈ dn U')
    have hC : ∀ v ∈ K, (v ∈ C ↔ lab v ∈ V) := fun v hv => by simp [C, hv]
    have hout : ∀ v, v ∉ K → (v ∈ C ↔ v ∈ dn U') := fun v hv => by simp [C, hv]
    have i1 : N.IsCut (insert A Z) C := fun p => by
      by_cases h1 : p = A
      · subst h1; rw [hC _ aK, labA]; simp [a1]
      · by_cases h2 : p = B
        · subst h2; rw [hC _ bK, labB]; simp [a2, h1, hB]
        · rw [hout _ (tK p h1 h2), dn_term]; exact hU' p
    have p1 := N.S_le i1
    rw [cut_split K, cut_win K lab hC] at p1
    have p2 := out_le K lab hs h0 hout hC (dn_in U')
    rw [cutN']
    change _ ≤ cut c V + _ at p1
    change _ ≤ _ + ∑ x, W x * |ind V x - ind (tr U') x| at p2
    linarith
  · rw [← N'.S_compl, ← N.S_compl]
    exact hY _ (by simp) (by simp)
end
end QG
