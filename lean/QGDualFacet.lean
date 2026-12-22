import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.StdSimplex
import QGDual

/-! # Proposition "dual": the Bell pair and the facets

A vector of the span of `H_N` outside `H_N` violates an extreme valid inequality. This replaces
"every valid inequality is a sum of facets": the valid inequalities, normalised on a basis of
entropy vectors, form a compact convex set, and a linear function has its minimum at an extreme
point of it. The number of facets does not matter. -/

namespace QGDual
open Finset QG

section
variable {P : Type} [Fintype P] [DecidableEq P]

/-- Coordinates of the entropy vectors with respect to finitely many of them. -/
theorem coordinates (P : Type) [Fintype P] [DecidableEq P] : ∃ (n : Type) (_ : Fintype n)
    (N : n → Network P) (k : (Finset P → ℝ) →ₗ[ℝ] (n → ℝ)),
    (∀ (a : n → ℝ) (i : n), ∑ j, a j * k (N i).S j = a i) ∧
    ∀ x ∈ Submodule.span ℝ (HEC P), x = ∑ i, k x i • (N i).S := by
  classical
  obtain ⟨b, hb, hs, hl⟩ := exists_linearIndependent ℝ (HEC P)
  haveI : Finite b := hl.finite
  haveI : Fintype b := Fintype.ofFinite b
  have hb' : ∀ i : b, ∃ N : Network P, N.S = i := fun i => hb i.2
  choose N hN using hb'
  have inj : Function.Injective (Fintype.linearCombination ℝ ((↑) : b → (Finset P → ℝ))) :=
    hl.fintypeLinearCombination_injective
  obtain ⟨k, hk⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 inj)
  have hk' : ∀ a, k (Fintype.linearCombination ℝ ((↑) : b → (Finset P → ℝ)) a) = a := fun a =>
    LinearMap.congr_fun hk a
  refine ⟨b, inferInstance, N, k, fun a i => ?_, fun x hx => ?_⟩
  · have := hk' (Pi.single i 1)
    rw [Fintype.linearCombination_apply_single, one_smul] at this
    rw [hN i, this]
    simp [Pi.single_apply]
  · rw [← hs] at hx
    have h1 : x ∈ LinearMap.range (Fintype.linearCombination ℝ ((↑) : b → (Finset P → ℝ))) := by
      rw [Fintype.range_linearCombination, Subtype.range_coe]; exact hx
    obtain ⟨a, rfl⟩ := h1
    rw [hk', Fintype.linearCombination_apply]
    exact sum_congr rfl fun i _ => by rw [hN i]

theorem dot_sum {n : Type} [Fintype n] (e : Finset P → ℝ) (a : n → ℝ) (S : n → Finset P → ℝ) :
    dot e (∑ i, a i • S i) = ∑ i, a i * dot e (S i) := by
  simp only [dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun X _ => by ring

/-- **A vector of the span of `H_N` that is not realisable violates an extreme valid inequality.** -/
theorem separate_extreme (x : Finset P → ℝ) (hx : x ∉ HEC P)
    (hs : x ∈ Submodule.span ℝ (HEC P)) : ∃ e, Extreme e ∧ dot e x < 0 := by
  classical
  obtain ⟨n, _, N, k, k1, k2⟩ := coordinates P
  -- the functional with the values `a i` on the vectors `N i`
  let E : (n → ℝ) → Finset P → ℝ := fun a X => ∑ i, a i * k (fun Y => if X = Y then 1 else 0) i
  have hE : ∀ a y, dot (E a) y = ∑ i, a i * k y i := fun a y => by
    have h1 : k y = ∑ X, y X • k (fun Y => if X = Y then 1 else 0) :=
      LinearMap.pi_apply_eq_sum_univ k y
    have h2 : ∀ i, k y i = ∑ X, y X * k (fun Y => if X = Y then 1 else 0) i := fun i => by
      rw [h1]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [dot, E, h2, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun X _ => by ring
  have hEN : ∀ a i, QG.val (E a) (N i) = a i := fun a i => by
    rw [← dot_S, hE]; exact k1 a i
  have hval : ∀ e : Finset P → ℝ, ∀ y ∈ Submodule.span ℝ (HEC P),
      dot e y = ∑ i, k y i * QG.val e (N i) := fun e y hy => by
    conv_lhs => rw [k2 y hy]
    exact dot_sum e _ _
  have hvalN : ∀ (e : Finset P → ℝ) (M : Network P), QG.val e M = ∑ i, k M.S i * QG.val e (N i) :=
    fun e M => hval e _ (Submodule.subset_span ⟨M, rfl⟩)
  -- normalised valid functionals
  obtain ⟨B, hBdef⟩ : ∃ B : Set (n → ℝ), B =
    stdSimplex ℝ n ∩ {a | ∀ M : Network P, 0 ≤ ∑ i, a i * k M.S i} := ⟨_, rfl⟩
  have memB : ∀ a, a ∈ B ↔ ((∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1) ∧
      ∀ M : Network P, 0 ≤ ∑ i, a i * k M.S i := fun a => by rw [hBdef]; exact Iff.rfl
  have hB : IsCompact B := by
    rw [hBdef]
    refine (isCompact_stdSimplex ℝ n).inter_right ?_
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun M => isClosed_le continuous_const
      (continuous_finset_sum _ fun i _ => (continuous_apply i).mul continuous_const)
  have BV : ∀ a ∈ B, Valid (E a) := fun a ha M => by
    rw [← dot_S, hE]; exact ((memB a).1 ha).2 M
  have toB : ∀ e : Finset P → ℝ, Valid e → ∀ s : ℝ, s = ∑ i, QG.val e (N i) → 0 < s →
      (fun i => QG.val e (N i) / s) ∈ B := fun e he s hs h => by
    refine (memB _).2 ⟨⟨fun i => div_nonneg (he _) h.le, ?_⟩, fun M => ?_⟩
    · rw [← sum_div, ← hs, div_self h.ne']
    · have : ∑ i, QG.val e (N i) / s * k M.S i = QG.val e M / s := by
        rw [hvalN e M, sum_div]; exact sum_congr rfl fun i _ => by ring
      exact (div_nonneg (he M) h.le).trans_eq this.symm
  -- values on `x`
  obtain ⟨L, hLdef⟩ : ∃ L : (n → ℝ) → ℝ, ∀ a, L a = ∑ i, a i * k x i := ⟨_, fun _ => rfl⟩
  have hL : Continuous L := by
    have : L = fun a => ∑ i, a i * k x i := funext hLdef
    rw [this]
    exact continuous_finset_sum _ fun i _ => (continuous_apply i).mul continuous_const
  have Llin : ∀ (s t : ℝ) (u v : n → ℝ), L (s • u + t • v) = s * L u + t * L v := fun s t u v => by
    rw [hLdef, hLdef, hLdef, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
  have zero : ∀ e : Finset P → ℝ, Valid e → ∑ i, QG.val e (N i) = 0 → ∀ M, QG.val e M = 0 :=
    fun e he h M => by
      have z := (sum_eq_zero_iff_of_nonneg fun i _ => he (N i)).1 h
      rw [hvalN e M]
      exact sum_eq_zero fun i hi => by rw [z i hi, mul_zero]
  obtain ⟨e, he, hex⟩ := separate x hx
  obtain ⟨s₀, hs₀⟩ : ∃ s, s = ∑ i, QG.val e (N i) := ⟨_, rfl⟩
  have he0 : 0 < s₀ := by
    rw [hs₀]
    refine lt_of_le_of_ne (sum_nonneg fun i _ => he _) fun h => ?_
    have z : ∑ i, k x i * QG.val e (N i) = 0 := sum_eq_zero fun i _ => by
      rw [zero e he h.symm (N i), mul_zero]
    rw [hval e x hs, z] at hex
    exact lt_irrefl _ hex
  have b0 := toB e he s₀ hs₀ he0
  obtain ⟨a₀, ha₀, hmin₀⟩ := hB.exists_isMinOn ⟨_, b0⟩ hL.continuousOn
  have hmin : ∀ y ∈ B, L a₀ ≤ L y := isMinOn_iff.1 hmin₀
  have neg : L a₀ < 0 := by
    have : L (fun i => QG.val e (N i) / s₀) = dot e x / s₀ := by
      rw [hLdef, hval e x hs, sum_div]; exact sum_congr rfl fun i _ => by ring
    exact (hmin _ b0).trans_lt (this.trans_lt (div_neg_of_neg_of_pos hex he0))
  -- an extreme point of the set where the minimum is attained
  obtain ⟨a, haF, hext⟩ := (hB.inter_right (isClosed_eq hL continuous_const) :
    IsCompact (B ∩ {a | L a = L a₀})).extremePoints_nonempty ⟨a₀, ha₀, rfl⟩
  have haB : a ∈ B := haF.1
  have haL : L a = L a₀ := haF.2
  have ha1 : ∑ i, a i = 1 := ((memB a).1 haB).1.2
  refine ⟨E a, ⟨BV a haB, fun e₁ e₂ h₁ h₂ hsum => ?_⟩, ?_⟩
  swap
  · rw [hE, ← hLdef, haL]; exact neg
  have hai : ∀ i, a i = QG.val e₁ (N i) + QG.val e₂ (N i) := fun i => by rw [← hsum, hEN]
  obtain ⟨s₁, hs₁⟩ : ∃ s, s = ∑ i, QG.val e₁ (N i) := ⟨_, rfl⟩
  obtain ⟨s₂, hs₂⟩ : ∃ s, s = ∑ i, QG.val e₂ (N i) := ⟨_, rfl⟩
  have hs1 : s₁ + s₂ = 1 := by
    rw [hs₁, hs₂, ← sum_add_distrib]
    exact (sum_congr rfl fun i _ => (hai i).symm).trans ha1
  have n1 : 0 ≤ s₁ := by rw [hs₁]; exact sum_nonneg fun i _ => h₁ (N i)
  have n2 : 0 ≤ s₂ := by rw [hs₂]; exact sum_nonneg fun i _ => h₂ (N i)
  rcases n1.eq_or_lt with z | p1
  · refine ⟨0, fun M => ?_⟩
    rw [zero e₁ h₁ (hs₁.symm.trans z.symm) M, zero_mul]
  rcases n2.eq_or_lt with z | p2
  · refine ⟨1, fun M => ?_⟩
    rw [hsum M, zero e₂ h₂ (hs₂.symm.trans z.symm) M, add_zero, one_mul]
  have b1 := toB e₁ h₁ s₁ hs₁ p1
  have b2 := toB e₂ h₂ s₂ hs₂ p2
  have comb : s₁ • (fun i => QG.val e₁ (N i) / s₁) + s₂ • (fun i => QG.val e₂ (N i) / s₂) = a := by
    funext i
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hai i,
      mul_comm s₁, mul_comm s₂, div_mul_cancel₀ _ p1.ne', div_mul_cancel₀ _ p2.ne']
  have La := Llin s₁ s₂ (fun i => QG.val e₁ (N i) / s₁) (fun i => QG.val e₂ (N i) / s₂)
  rw [comb, haL] at La
  have m1 := hmin _ b1
  have m2 := hmin _ b2
  have h5 : s₁ * L a₀ + s₂ * L a₀ = L a₀ := by rw [← add_mul, hs1, one_mul]
  have l1 : L (fun i => QG.val e₁ (N i) / s₁) = L a₀ := by
    refine le_antisymm ?_ m1
    by_contra hcon
    have h3 := mul_lt_mul_of_pos_left (not_le.1 hcon) p1
    have h4 := mul_le_mul_of_nonneg_left m2 p2.le
    linarith
  have l2 : L (fun i => QG.val e₂ (N i) / s₂) = L a₀ := by
    refine le_antisymm ?_ m2
    by_contra hcon
    have h3 := mul_lt_mul_of_pos_left (not_le.1 hcon) p2
    have h4 := mul_le_mul_of_nonneg_left m1 p1.le
    linarith
  have eq : (fun i => QG.val e₁ (N i) / s₁) = a :=
    hext ⟨b1, l1⟩ ⟨b2, l2⟩ ⟨s₁, s₂, p1, p2, hs1, comb⟩
  refine ⟨s₁, fun M => ?_⟩
  rw [hvalN e₁, hvalN (E a), mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have q : QG.val e₁ (N i) / s₁ = a i := congrFun eq i
  rw [hEN, (div_eq_iff p1.ne').1 q]; ring

theorem bell_I_self {A B : P} (h : A ≠ B) : (bell A B).I A B = 2 := by
  unfold Network.I
  rw [bell_S h, bell_S h, bell_S h]
  simp [h, h.symm] <;> norm_num

/-- **Proposition "dual".** For two parties `A ≠ B` the following are equivalent.
(i) Every facet `e` (extreme valid inequality) with `e(b_AB) > 0` is a multiple of `i_AB`.
(ii) For every graph the vector `S - (1/2) i_AB(S) b_AB` is realisable. -/
theorem dual {A B : P} (h : A ≠ B) :
    (∀ e : Finset P → ℝ, Extreme e → 0 < QG.val e (bell A B) →
      ∃ t : ℝ, ∀ N : Network P, QG.val e N = t * N.I A B) ↔ BellRemovable A B := by
  constructor
  · intro H N
    by_contra hcon
    have hs : removed N A B ∈ Submodule.span ℝ (HEC P) := by
      have : removed N A B = N.S - (N.I A B / 2) • (bell A B).S := by
        funext X; simp [removed]
      rw [this]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨N, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨bell A B, rfl⟩))
    obtain ⟨e, he, hneg⟩ := separate_extreme _ hcon hs
    rw [dot_removed] at hneg
    have hI := N.I_nonneg A B
    have hN := he.1 N
    have pos : 0 < QG.val e (bell A B) := by
      by_contra hc
      push Not at hc
      have := mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hc zero_le_two) hI
      linarith
    obtain ⟨t, ht⟩ := H e he pos
    rw [ht N, ht (bell A B), bell_I_self h] at hneg
    have : t * N.I A B - t * 2 / 2 * N.I A B = 0 := by ring
    linarith
  · intro H e he hpos
    set c := QG.val e (bell A B) / 2 with hc
    have c0 : 0 < c := by positivity
    let e₁ : Finset P → ℝ := fun X => c * ((if X = {A} then 1 else 0) + (if X = {B} then 1 else 0)
      - (if X = {A, B} then 1 else 0))
    have v1 : ∀ N, QG.val e₁ N = c * N.I A B := by
      intro N
      simp only [QG.val, e₁, mul_assoc, ← Finset.mul_sum, sub_mul, add_mul, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        if_true, Network.I]
    have v2 : ∀ N, QG.val (fun X => e X - e₁ X) N = QG.val e N - QG.val e₁ N := by
      intro N; simp only [QG.val, sub_mul, Finset.sum_sub_distrib]
    obtain ⟨t, ht⟩ := he.2 e₁ (fun X => e X - e₁ X)
      (fun N => by rw [v1]; exact mul_nonneg c0.le (N.I_nonneg A B))
      (fun N => by rw [v2, v1]; exact (removable_iff_valid A B).1 H e he.1 N)
      (fun N => by rw [v2]; ring)
    have tb := ht (bell A B)
    rw [v1, bell_I_self h] at tb
    have t1 : t = 1 := by
      have : t * QG.val e (bell A B) = 1 * QG.val e (bell A B) := by rw [← tb, hc]; ring
      exact mul_right_cancel₀ hpos.ne' this
    exact ⟨c, fun N => by have := ht N; rw [v1, t1, one_mul] at this; exact this.symm⟩
end
end QGDual

#print axioms QGDual.separate_extreme
#print axioms QGDual.dual
