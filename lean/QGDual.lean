import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.Compact
import QGThmA

/-! # The set of entropy vectors is a closed convex cone, and the first half of the duality

`HEC` is the set `H_N` of all vectors `S_G`. It is closed under addition (glue two graphs at the
parties) and under scaling, and it is closed: finitely many vertices suffice, and weights above all
entropies can be lowered. So a vector outside `HEC` violates a valid inequality. -/

namespace QGDual
open Finset QG

section
variable {P : Type} [Fintype P] [DecidableEq P]

/-- The set `H_N` of all entropy vectors of graphs. -/
def HEC (P : Type) [Fintype P] [DecidableEq P] : Set (Finset P → ℝ) := Set.range Network.S

/-- `e(S) = ∑ e_X S(X)` for any vector `S`. -/
def dot (e S : Finset P → ℝ) : ℝ := ∑ X, e X * S X

theorem dot_S (e : Finset P → ℝ) (N : Network P) : dot e N.S = QG.val e N := rfl

/-! ## Finitely many vertices suffice -/

/-- A graph whose vertices are the sets of regions; the party `p` is `{X | p ∈ X}`. -/
def cube (w : Finset (Finset P) → Finset (Finset P) → ℝ) (h1 : ∀ u v, w u v = w v u)
    (h2 : ∀ u v, 0 ≤ w u v) : Network P where
  V := Finset (Finset P)
  w := w
  w_symm := h1
  w_nonneg := h2
  term p := univ.filter fun X => p ∈ X
  term_inj p q h := by
    have h : (univ.filter fun X : Finset P => p ∈ X) = univ.filter fun X : Finset P => q ∈ X := h
    have : ({p} : Finset P) ∈ univ.filter fun X : Finset P => q ∈ X := by
      rw [← h]; simp
    exact (by simpa using this : q = p).symm

/-- The entropies of `cube w` as a function of the weights. -/
noncomputable def cubeS (w : Finset (Finset P) → Finset (Finset P) → ℝ) (X : Finset P) : ℝ :=
  ((cube (P := P) (fun _ _ => 0) (fun _ _ => rfl) (fun _ _ => le_rfl)).cuts X).inf'
    (Network.cuts_nonempty _ X) (cut w)

theorem cube_S (w : Finset (Finset P) → Finset (Finset P) → ℝ) (h1 : ∀ u v, w u v = w v u)
    (h2 : ∀ u v, 0 ≤ w u v) : (cube w h1 h2).S = cubeS w := rfl

theorem reduce (N : Network P) : ∃ (w : Finset (Finset P) → Finset (Finset P) → ℝ)
    (h1 : ∀ u v, w u v = w v u) (h2 : ∀ u v, 0 ≤ w u v), (cube w h1 h2).S = N.S := by
  choose U hU hS using N.exists_S
  let φ : N.V → Finset (Finset P) := fun v => univ.filter fun X => v ∈ U X
  refine ⟨push φ N.w, push_symm φ N.w_symm, push_nonneg φ N.w_nonneg, ?_⟩
  funext X
  apply le_antisymm
  · obtain ⟨W, hW⟩ : ∃ W : Finset (Finset (Finset P)), ∀ t, t ∈ W ↔ X ∈ t :=
      ⟨univ.filter fun t => X ∈ t, fun t => by simp⟩
    have h : ∀ p, (univ.filter fun Y : Finset P => p ∈ Y) ∈ W ↔ p ∈ X := fun p => by
      rw [hW]; simp
    refine (Network.S_le (cube (push φ N.w) (push_symm φ N.w_symm) (push_nonneg φ N.w_nonneg))
      (U := W) h).trans (le_of_eq ?_)
    refine (cut_push φ N.w W).trans ?_
    rw [← hS X]
    congr 1
    ext v
    rw [mem_filter, hW]
    simp [φ]
  · refine Network.le_S _ fun (W : Finset (Finset (Finset P))) hW => ?_
    have hW' : ∀ p, (univ.filter fun Y : Finset P => p ∈ Y) ∈ W ↔ p ∈ X := hW
    have hc : N.IsCut X (univ.filter fun v => φ v ∈ W) := fun p => by
      have e : φ (N.term p) = univ.filter fun Y : Finset P => p ∈ Y := by
        ext Y
        simp only [φ, mem_filter, mem_univ, true_and]
        exact hU Y p
      rw [mem_filter, e, hW' p]
      simp
    exact (N.S_le hc).trans (le_of_eq (cut_push φ N.w W).symm)

theorem cut_mono {V : Type} [Fintype V] [DecidableEq V] {w w' : V → V → ℝ}
    (h : ∀ u v, w u v ≤ w' u v) (U : Finset V) : cut w U ≤ cut w' U :=
  sum_le_sum fun _ _ => sum_le_sum fun _ _ => h _ _

/-- The graph with all weights lowered to `C ≥ 0` where they are larger. -/
noncomputable def recap (N : Network P) (C : ℝ) (hC : 0 ≤ C) : Network P where
  V := N.V
  w u v := min (N.w u v) C
  w_symm u v := by rw [N.w_symm]
  w_nonneg u v := le_min (N.w_nonneg u v) hC
  term := N.term
  term_inj := N.term_inj

/-- Weights above all entropies can be lowered. -/
theorem recap_S (N : Network P) (C : ℝ) (hC : 0 ≤ C) (hS : ∀ X, N.S X ≤ C) (X : Finset P) :
    (recap N C hC).S X = N.S X := by
  apply le_antisymm
  · obtain ⟨U, hU, e⟩ := N.exists_S X
    rw [← e]
    exact ((recap N C hC).S_le (U := U) hU).trans
      (cut_mono (w := fun u v => min (N.w u v) C) (w' := N.w) (fun u v => min_le_left _ _) U)
  · refine (recap N C hC).le_S fun (U : Finset N.V) hU => ?_
    have hU' : N.IsCut X U := hU
    change N.S X ≤ cut (fun u v => min (N.w u v) C) U
    by_cases H : ∀ u ∈ U, ∀ v ∈ Uᶜ, N.w u v ≤ C
    · refine (N.S_le hU').trans (le_of_eq ?_)
      exact sum_congr rfl fun u hu => sum_congr rfl fun v hv => (min_eq_left (H u hu v hv)).symm
    · push Not at H
      obtain ⟨u, hu, v, hv, h⟩ := H
      have n : ∀ a b, 0 ≤ min (N.w a b) C := fun a b => le_min (N.w_nonneg a b) hC
      have s1 : min (N.w u v) C ≤ ∑ b ∈ Uᶜ, min (N.w u b) C :=
        single_le_sum (f := fun b => min (N.w u b) C) (fun b _ => n u b) hv
      have s2 : ∑ b ∈ Uᶜ, min (N.w u b) C ≤ ∑ a ∈ U, ∑ b ∈ Uᶜ, min (N.w a b) C :=
        single_le_sum (f := fun a => ∑ b ∈ Uᶜ, min (N.w a b) C)
          (fun a _ => sum_nonneg fun b _ => n a b) hu
      rw [min_eq_right h.le] at s1
      exact (hS X).trans (s1.trans s2)

theorem recap_cube (w : Finset (Finset P) → Finset (Finset P) → ℝ) (h1 : ∀ u v, w u v = w v u)
    (h2 : ∀ u v, 0 ≤ w u v) (C : ℝ) (hC : 0 ≤ C) :
    (recap (cube w h1 h2) C hC).S = cubeS (fun u v => min (w u v) C) :=
  cube_S (fun u v => min (w u v) C) (recap (cube w h1 h2) C hC).w_symm
    (recap (cube w h1 h2) C hC).w_nonneg

theorem cubeS_continuous : Continuous (cubeS (P := P)) := by
  refine continuous_pi fun X => ?_
  refine Continuous.finset_inf'_apply (Network.cuts_nonempty _ X) fun U _ => ?_
  unfold cut
  exact continuous_finset_sum _ fun u _ => continuous_finset_sum _ fun v _ => by fun_prop

/-- **`H_N` is closed.** -/
theorem HEC_closed : IsClosed (HEC P) := by
  refine isClosed_of_closure_subset fun S hS => ?_
  set C : ℝ := ∑ X, |S X| + 1 with hC
  have C0 : 0 ≤ C := by positivity
  have hSC : ∀ X, S X < C := fun X => by
    have := single_le_sum (f := fun X => |S X|) (fun X _ => abs_nonneg _) (mem_univ X)
    have := le_abs_self (S X)
    simp only [hC]; linarith
  let O : Set (Finset P → ℝ) := {T | ∀ X, T X < C}
  have hO : IsOpen O := by
    simp only [O, Set.setOf_forall]
    exact isOpen_iInter_of_finite fun X => isOpen_lt (continuous_apply X) continuous_const
  let K : Set (Finset (Finset P) → Finset (Finset P) → ℝ) :=
    Set.Icc (fun _ _ => 0) (fun _ _ => C) ∩ {w | ∀ u v, w u v = w v u}
  have hK : IsCompact K := by
    refine isCompact_Icc.inter_right ?_
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun u => isClosed_iInter fun v =>
      isClosed_eq (by fun_prop) (by fun_prop)
  have hKc : IsClosed (cubeS (P := P) '' K) := (hK.image cubeS_continuous).isClosed
  have sub : O ∩ HEC P ⊆ cubeS (P := P) '' K := by
    rintro T ⟨hT, N, rfl⟩
    obtain ⟨w, h1, h2, h3⟩ := reduce N
    have h4 := recap_S (cube w h1 h2) C C0 (fun X => by rw [h3]; exact (hT X).le)
    refine ⟨fun u v => min (w u v) C, ⟨⟨fun u v => le_min (h2 u v) C0,
      fun u v => min_le_right _ _⟩, fun u v => by simp only [h1 u v]⟩, ?_⟩
    rw [← recap_cube w h1 h2 C C0, ← h3]
    exact funext h4
  have : S ∈ cubeS (P := P) '' K :=
    closure_minimal sub hKc (hO.inter_closure ⟨hSC, hS⟩)
  obtain ⟨w, ⟨⟨k1, -⟩, k2⟩, rfl⟩ := this
  exact ⟨cube w k2 (fun u v => k1 u v), rfl⟩

/-! ## Sums and multiples -/

/-- All weights multiplied by `t ≥ 0`. -/
def scale (N : Network P) (t : ℝ) (ht : 0 ≤ t) : Network P where
  V := N.V
  w u v := t * N.w u v
  w_symm u v := by rw [N.w_symm]
  w_nonneg u v := mul_nonneg ht (N.w_nonneg u v)
  term := N.term
  term_inj := N.term_inj

theorem scale_S (N : Network P) (t : ℝ) (ht : 0 ≤ t) (X : Finset P) :
    (scale N t ht).S X = t * N.S X := by
  have c : ∀ U : Finset N.V, cut (fun u v => t * N.w u v) U = t * cut N.w U := fun U => by
    simp only [cut, mul_sum]
  apply le_antisymm
  · obtain ⟨U, hU, e⟩ := N.exists_S X
    rw [← e, ← c U]
    exact (scale N t ht).S_le (U := U) hU
  · refine (scale N t ht).le_S fun U hU => ?_
    exact (mul_le_mul_of_nonneg_left (N.S_le (U := U) hU) ht).trans (le_of_eq (c U).symm)

open Classical in
/-- Where a vertex of the second graph goes: the parties are identified. -/
noncomputable def glueMap (N₁ N₂ : Network P) (v : N₂.V) : N₁.V ⊕ N₂.V :=
  if h : ∃ p, N₂.term p = v then .inl (N₁.term h.choose) else .inr v

theorem glueMap_term (N₁ N₂ : Network P) (p : P) :
    glueMap N₁ N₂ (N₂.term p) = .inl (N₁.term p) := by
  have h : ∃ q, N₂.term q = N₂.term p := ⟨p, rfl⟩
  unfold glueMap
  rw [dif_pos h, N₂.term_inj h.choose_spec]

/-- Two graphs glued at the parties. -/
noncomputable def glue (N₁ N₂ : Network P) : Network P where
  V := N₁.V ⊕ N₂.V
  w a b := push Sum.inl N₁.w a b + push (glueMap N₁ N₂) N₂.w a b
  w_symm a b := by
    rw [push_symm Sum.inl N₁.w_symm, push_symm (glueMap N₁ N₂) N₂.w_symm]
  w_nonneg a b := add_nonneg (push_nonneg _ N₁.w_nonneg a b) (push_nonneg _ N₂.w_nonneg a b)
  term p := .inl (N₁.term p)
  term_inj p q h := N₁.term_inj (Sum.inl_injective h)

theorem glue_S (N₁ N₂ : Network P) (X : Finset P) : (glue N₁ N₂).S X = N₁.S X + N₂.S X := by
  have c : ∀ U : Finset (N₁.V ⊕ N₂.V), cut (glue N₁ N₂).w U
      = cut N₁.w (univ.filter fun v => Sum.inl v ∈ U)
        + cut N₂.w (univ.filter fun v => glueMap N₁ N₂ v ∈ U) := fun U => by
    rw [← cut_push, ← cut_push, ← cut_add]; rfl
  apply le_antisymm
  · obtain ⟨U₁, h₁, e₁⟩ := N₁.exists_S X
    obtain ⟨U₂, h₂, e₂⟩ := N₂.exists_S X
    have h : ∀ p, (Sum.inl (N₁.term p) : N₁.V ⊕ N₂.V) ∈ U₁.disjSum U₂ ↔ p ∈ X := fun p => by
      rw [inl_mem_disjSum]; exact h₁ p
    refine ((glue N₁ N₂).S_le (U := U₁.disjSum U₂) h).trans (le_of_eq ?_)
    refine (c _).trans ?_
    rw [← e₁, ← e₂]
    congr 2
    · ext v; simp
    · ext v
      simp only [mem_filter, mem_univ, true_and]
      by_cases hv : ∃ p, N₂.term p = v
      · obtain ⟨p, rfl⟩ := hv
        rw [glueMap_term, inl_mem_disjSum, h₁ p, h₂ p]
      · unfold glueMap; rw [dif_neg hv, inr_mem_disjSum]
  · refine (glue N₁ N₂).le_S fun U hU => ?_
    refine le_trans (add_le_add (N₁.S_le fun p => ?_) (N₂.S_le fun p => ?_)) (le_of_eq (c U).symm)
    · simp only [mem_filter, mem_univ, true_and]; exact hU p
    · simp only [mem_filter, mem_univ, true_and, glueMap_term]; exact hU p

theorem HEC_convex : Convex ℝ (HEC P) := by
  rintro _ ⟨N₁, rfl⟩ _ ⟨N₂, rfl⟩ a b ha hb _
  refine ⟨glue (scale N₁ a ha) (scale N₂ b hb), ?_⟩
  funext X
  rw [glue_S, scale_S, scale_S]; rfl

theorem HEC_smul (N : Network P) (t : ℝ) (ht : 0 ≤ t) : t • N.S ∈ HEC P :=
  ⟨scale N t ht, funext fun X => scale_S N t ht X⟩

theorem HEC_zero : (0 : Finset P → ℝ) ∈ HEC P := by
  have := HEC_smul (cube (P := P) (fun _ _ => 0) (fun _ _ => rfl) (fun _ _ => le_rfl)) 0 le_rfl
  rwa [zero_smul] at this

/-- **A vector that is not realisable violates a valid inequality.** -/
theorem separate (x : Finset P → ℝ) (hx : x ∉ HEC P) : ∃ e, Valid e ∧ dot e x < 0 := by
  obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_point_closed HEC_convex HEC_closed hx
  have u0 : u < 0 := by simpa using h2 0 HEC_zero
  let e : Finset P → ℝ := fun X => f fun Y => if X = Y then 1 else 0
  have he : ∀ y, dot e y = f y := fun y => by
    have := LinearMap.pi_apply_eq_sum_univ (f : (Finset P → ℝ) →ₗ[ℝ] ℝ) y
    simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at this
    rw [this]
    exact sum_congr rfl fun X _ => mul_comm _ _
  refine ⟨e, fun N => ?_, by rw [he]; linarith⟩
  rw [← dot_S, he]
  by_contra hcon
  push Not at hcon
  have := h2 _ (HEC_smul N (u / f N.S) (div_nonneg_of_nonpos u0.le hcon.le))
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hcon.ne] at this
  exact lt_irrefl _ this

/-! ## Removing the Bell pair -/

/-- `S - (1/2) i_AB(S) b`. -/
noncomputable def removed (N : Network P) (A B : P) : Finset P → ℝ := fun X =>
  N.S X - N.I A B / 2 * (bell A B).S X

/-- Statement (ii): for every graph the vector `S - (1/2) i_AB(S) b` is realisable. -/
def BellRemovable (A B : P) : Prop := ∀ N : Network P, removed N A B ∈ HEC P

theorem dot_removed (e : Finset P → ℝ) (N : Network P) (A B : P) :
    dot e (removed N A B) = QG.val e N - QG.val e (bell A B) / 2 * N.I A B := by
  simp only [dot, removed, QG.val, mul_sub, sum_sub_distrib]
  congr 1
  rw [sum_div, sum_mul]
  exact sum_congr rfl fun X _ => by ring

/-- **Duality, first form.** The Bell pair can be removed from every graph if and only if the Bell
part can be removed from every valid inequality. -/
theorem removable_iff_valid (A B : P) : BellRemovable A B ↔
    ∀ e : Finset P → ℝ, Valid e → ∀ N : Network P, 0 ≤ QG.val e N - QG.val e (bell A B) / 2 * N.I A B := by
  constructor
  · intro H e he N
    obtain ⟨N', h⟩ := H N
    rw [← dot_removed, ← h]
    exact he N'
  · intro H N
    by_contra hcon
    obtain ⟨e, he, h⟩ := separate _ hcon
    rw [dot_removed] at h
    exact absurd (H e he N) (not_le.2 h)
end
end QGDual

#print axioms QGDual.HEC_closed
#print axioms QGDual.HEC_convex
#print axioms QGDual.separate
#print axioms QGDual.removable_iff_valid
