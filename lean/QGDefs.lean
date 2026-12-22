import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push

/-! # Definitions for Theorem A (graph entropies) and their basic properties -/

namespace QG
open Finset

/-- A finite weighted graph whose vertices include one vertex for each party `p : P`.
`w u v` is the weight of the edge `uv` (0 if there is no edge); loops never count. -/
structure Network (P : Type) where
  V : Type
  [fin : Fintype V]
  [dec : DecidableEq V]
  w : V → V → ℝ
  w_symm : ∀ u v, w u v = w v u
  w_nonneg : ∀ u v, 0 ≤ w u v
  term : P → V
  term_inj : Function.Injective term

attribute [instance] Network.fin Network.dec

/-- Total weight of the edges with exactly one end in `U`: each such edge is counted once,
from its end inside `U`. -/
def cut {V : Type} [Fintype V] [DecidableEq V] (w : V → V → ℝ) (U : Finset V) : ℝ :=
  ∑ u ∈ U, ∑ v ∈ Uᶜ, w u v

section
variable {P : Type}

/-- `U` is a cut for the region `X`: the parties in `U` are exactly those of `X`. -/
def Network.IsCut (N : Network P) (X : Finset P) (U : Finset N.V) : Prop :=
  ∀ p, N.term p ∈ U ↔ p ∈ X

theorem Network.exists_isCut (N : Network P) (X : Finset P) : ∃ U, N.IsCut X U := by
  classical
  refine ⟨X.image N.term, fun p => ?_⟩
  simp [N.term_inj.eq_iff]

open Classical in
/-- All cuts for the region `X`. -/
noncomputable def Network.cuts (N : Network P) (X : Finset P) : Finset (Finset N.V) :=
  univ.filter (N.IsCut X)

theorem Network.cuts_nonempty (N : Network P) (X : Finset P) : (N.cuts X).Nonempty := by
  obtain ⟨U, hU⟩ := N.exists_isCut X
  exact ⟨U, by simp [Network.cuts, hU]⟩

/-- The entropy of the region `X`: the minimum weight of a cut for `X`. -/
noncomputable def Network.S (N : Network P) (X : Finset P) : ℝ :=
  (N.cuts X).inf' (N.cuts_nonempty X) (cut N.w)

/-- Mutual information of two parties, `I(A:B) = S(A) + S(B) - S(AB)`. -/
noncomputable def Network.I [DecidableEq P] (N : Network P) (A B : P) : ℝ :=
  N.S {A} + N.S {B} - N.S {A, B}

theorem Network.S_le (N : Network P) {X : Finset P} {U : Finset N.V} (h : N.IsCut X U) :
    N.S X ≤ cut N.w U :=
  Finset.inf'_le _ (by simp [Network.cuts, h])

theorem Network.exists_S (N : Network P) (X : Finset P) :
    ∃ U, N.IsCut X U ∧ cut N.w U = N.S X := by
  obtain ⟨U, hU, h⟩ := Finset.exists_mem_eq_inf' (N.cuts_nonempty X) (cut N.w)
  exact ⟨U, by simpa [Network.cuts] using hU, h.symm⟩

theorem Network.le_S (N : Network P) {X : Finset P} {s : ℝ}
    (h : ∀ U, N.IsCut X U → s ≤ cut N.w U) : s ≤ N.S X := by
  obtain ⟨U, hU, e⟩ := N.exists_S X
  exact e ▸ h U hU
end

/-! ## Elementary facts on cuts -/
section
variable {V V' : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']

theorem cut_if (w : V → V → ℝ) (U : Finset V) :
    cut w U = ∑ u, ∑ v, if u ∈ U ∧ v ∉ U then w u v else 0 := by
  have h : ∀ u, (∑ v, if u ∈ U ∧ v ∉ U then w u v else 0)
      = if u ∈ U then ∑ v ∈ Uᶜ, w u v else 0 := by
    intro u
    by_cases hu : u ∈ U
    · simp only [hu, true_and, if_true]
      rw [← Finset.sum_filter]
      congr 1
      ext v; simp
    · simp [hu]
  simp only [h, cut]
  rw [← Finset.sum_filter]
  congr 1
  ext v; simp

theorem cut_nonneg {w : V → V → ℝ} (hw : ∀ u v, 0 ≤ w u v) (U : Finset V) : 0 ≤ cut w U :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hw _ _

theorem cut_compl {w : V → V → ℝ} (hw : ∀ u v, w u v = w v u) (U : Finset V) :
    cut w Uᶜ = cut w U := by
  unfold cut
  rw [compl_compl, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => hw _ _

theorem cut_add (w₁ w₂ : V → V → ℝ) (U : Finset V) :
    cut (fun u v => w₁ u v + w₂ u v) U = cut w₁ U + cut w₂ U := by
  simp [cut, Finset.sum_add_distrib]

/-- Push the weights of a graph forward along a map of the vertices (merge vertices). -/
def push (φ : V → V') (w : V → V → ℝ) (a b : V') : ℝ :=
  ∑ u, ∑ v, if φ u = a ∧ φ v = b then w u v else 0

theorem push_nonneg (φ : V → V') {w : V → V → ℝ} (hw : ∀ u v, 0 ≤ w u v) (a b : V') :
    0 ≤ push φ w a b :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> simp [hw]

theorem push_symm (φ : V → V') {w : V → V → ℝ} (hw : ∀ u v, w u v = w v u) (a b : V') :
    push φ w a b = push φ w b a := by
  unfold push
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [hw v u]
  simp only [and_comm]

theorem cut_push (φ : V → V') (w : V → V → ℝ) (U : Finset V') :
    cut (push φ w) U = cut w (univ.filter fun v => φ v ∈ U) := by
  rw [cut_if]
  have h1 : ∀ a b : V', (if a ∈ U ∧ b ∉ U then push φ w a b else 0)
      = ∑ u, ∑ v, if φ u = a then (if φ v = b then
          (if φ u ∈ U ∧ φ v ∉ U then w u v else 0) else 0) else 0 := by
    intro a b
    by_cases hab : a ∈ U ∧ b ∉ U
    · rw [if_pos hab]
      unfold push
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases h1 : φ u = a
      · by_cases h2 : φ v = b
        · subst h1; subst h2; simp [hab]
        · simp [h2]
      · simp [h1]
    · rw [if_neg hab]
      symm
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
      by_cases h1 : φ u = a
      · by_cases h2 : φ v = b
        · subst h1; subst h2; simp only [if_true, if_neg hab]
        · simp [h2]
      · simp [h1]
  simp only [h1]
  rw [cut_if]
  calc _ = ∑ a : V', ∑ u, ∑ b : V', ∑ v, (if φ u = a then (if φ v = b then
          (if φ u ∈ U ∧ φ v ∉ U then w u v else 0) else 0) else 0) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ u, ∑ a : V', ∑ b : V', ∑ v, (if φ u = a then (if φ v = b then
          (if φ u ∈ U ∧ φ v ∉ U then w u v else 0) else 0) else 0) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun u _ => ?_
        have h2 : ∀ a : V', (∑ b : V', ∑ v, (if φ u = a then (if φ v = b then
          (if φ u ∈ U ∧ φ v ∉ U then w u v else 0) else 0) else 0))
          = if φ u = a then ∑ v, (if φ u ∈ U ∧ φ v ∉ U then w u v else 0) else 0 := by
          intro a
          rw [Finset.sum_comm]
          split_ifs
          · exact Finset.sum_congr rfl fun v _ => by simp
          · simp
        simp only [h2]
        simp
end
end QG
