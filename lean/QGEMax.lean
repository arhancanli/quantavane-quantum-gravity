import QGGraph
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice

/-! # Theorem E, part 2: small steps can be continued up to `g`

Every graph has the entropies of a graph on ONE fixed vertex set, the sets of regions (a vertex `v`
goes to the set of all `X` whose chosen min cut contains `v`), and large weights can be cut off.
So the graphs that matter form a compact set and a largest extraction exists. -/

namespace QGE
open Finset QG

section
variable {P : Type} [Fintype P] [DecidableEq P]

/-- The fixed vertex set. -/
abbrev Lab (P : Type) := Finset (Finset P)

/-- The vertex of the party `p`: all regions containing `p`. -/
def tt (p : P) : Lab P := univ.filter fun X => p ∈ X

theorem tt_inj : Function.Injective (tt : P → Lab P) := fun p q h => by
  have : ({p} : Finset P) ∈ tt q := by rw [← h]; simp [tt]
  simpa [tt, eq_comm] using this

/-- The graph with weights `w` on the fixed vertex set. -/
def uN (w : Lab P → Lab P → ℝ) (hs : ∀ u v, w u v = w v u) (h0 : ∀ u v, 0 ≤ w u v) : Network P where
  V := Lab P
  w := w
  w_symm := hs
  w_nonneg := h0
  term := tt
  term_inj := tt_inj

/-- The cuts for `X` in the fixed vertex set. -/
def uc (X : Finset P) : Finset (Finset (Lab P)) := univ.filter fun U => ∀ p, tt p ∈ U ↔ p ∈ X

theorem mem_uc (X : Finset P) (U : Finset (Lab P)) : U ∈ uc X ↔ ∀ p, tt p ∈ U ↔ p ∈ X := by
  unfold uc
  exact ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩

/-- All vertices (sets of regions) that contain `X`: this is a cut for `X`. -/
theorem star_mem (X : Finset P) : (univ.filter fun L : Lab P => X ∈ L) ∈ uc X := by
  rw [mem_uc]
  intro p
  simp only [tt, Finset.mem_filter, Finset.mem_univ, true_and]

theorem uc_ne (X : Finset P) : (uc X).Nonempty := ⟨_, star_mem X⟩

/-- The entropy as a function of the weights. -/
noncomputable def ent (w : Lab P → Lab P → ℝ) (X : Finset P) : ℝ := (uc X).inf' (uc_ne X) (cut w)

theorem uN_S (w : Lab P → Lab P → ℝ) (hs : ∀ u v, w u v = w v u) (h0 : ∀ u v, 0 ≤ w u v)
    (X : Finset P) : (uN w hs h0).S X = ent w X := by
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun U hU => ?_
    exact (uN w hs h0).S_le (X := X) (U := U) ((mem_uc X U).1 hU)
  · refine (uN w hs h0).le_S fun U hU => ?_
    have h : (U : Finset (Lab P)) ∈ uc X := (mem_uc X U).2 hU
    exact Finset.inf'_le (cut w) h

theorem S_nonneg (N : Network P) (X : Finset P) : 0 ≤ N.S X :=
  N.le_S fun U _ => cut_nonneg N.w_nonneg U

/-- Every graph can be moved to the fixed vertex set, with weights at most `M`; the entropies stay
the same as far as they are at most `M`. -/
theorem universal (N : Network P) (M : ℝ) (hM : 0 ≤ M) :
    ∃ w : Lab P → Lab P → ℝ, (∀ u v, w u v = w v u) ∧ (∀ u v, 0 ≤ w u v) ∧ (∀ u v, w u v ≤ M) ∧
      ∀ X, ent w X ≤ N.S X ∧ min (N.S X) M ≤ ent w X := by
  classical
  choose U hU hUS using fun X => N.exists_S X
  let lab : N.V → Lab P := fun v => univ.filter fun X => v ∈ U X
  have labt : ∀ p, lab (N.term p) = tt p := fun p => by
    ext X; simp only [lab, tt, Finset.mem_filter, Finset.mem_univ, true_and]; exact hU X p
  let w₀ := push lab N.w
  have w0n : ∀ a b, 0 ≤ w₀ a b := push_nonneg lab N.w_nonneg
  refine ⟨fun a b => min (w₀ a b) M, fun a b => by simp only [w₀]; rw [push_symm lab N.w_symm],
    fun a b => le_min (w0n a b) hM, fun a b => min_le_right _ _, fun X => ⟨?_, ?_⟩⟩
  · refine (Finset.inf'_le (cut _) (star_mem X)).trans ?_
    have h2 : cut w₀ (univ.filter fun L : Lab P => X ∈ L) = N.S X := by
      rw [cut_push, ← hUS X]
      congr 1
      ext v; simp [lab]
    rw [← h2]
    exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => min_le_left _ _
  · refine Finset.le_inf' _ _ fun C hC => ?_
    have hC' := (mem_uc X C).1 hC
    by_cases k : ∀ a ∈ C, ∀ b ∈ Cᶜ, w₀ a b ≤ M
    · have e : cut (fun a b => min (w₀ a b) M) C = cut w₀ C :=
        Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => min_eq_left (k a ha b hb)
      rw [e, cut_push]
      refine (min_le_left _ _).trans (N.S_le fun p => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, labt]
      exact hC' p
    · push Not at k
      obtain ⟨a, ha, b, hb, hab⟩ := k
      have n0 : ∀ a b, 0 ≤ min (w₀ a b) M := fun a b => le_min (w0n a b) hM
      calc min (N.S X) M ≤ M := min_le_right _ _
        _ = min (w₀ a b) M := (min_eq_right hab.le).symm
        _ ≤ ∑ b ∈ Cᶜ, min (w₀ a b) M :=
            Finset.single_le_sum (f := fun b => min (w₀ a b) M) (fun b _ => n0 a b) hb
        _ ≤ _ := Finset.single_le_sum (f := fun a => ∑ b ∈ Cᶜ, min (w₀ a b) M)
            (fun a _ => Finset.sum_nonneg fun b _ => n0 a b) ha

/-- `N'` is `N` with the regions separating `A` from `B` lowered: all of them by at least `x`, those
in `𝒵` by at most `x`, and the regions without `A`, `B` unchanged. -/
def Down (A B : P) (𝒵 : Set (Finset P)) (N N' : Network P) (x : ℝ) : Prop :=
  (∀ X, A ∈ X → B ∉ X → N'.S X ≤ N.S X - x) ∧ (∀ X ∈ 𝒵, N.S X - x ≤ N'.S X) ∧
    ∀ Y, A ∉ Y → B ∉ Y → N'.S Y = N.S Y

/-- Weights `≤ M` on the fixed vertex set together with an extraction `x ≤ g`. -/
def Adm (A B : P) (𝒵 : Set (Finset P)) (N : Network P) (M : ℝ) : Set ((Lab P → Lab P → ℝ) × ℝ) :=
  {q | (∀ u v, q.1 u v = q.1 v u) ∧ (∀ u v, 0 ≤ q.1 u v) ∧ (∀ u v, q.1 u v ≤ M) ∧ 0 ≤ q.2 ∧
    q.2 ≤ N.I A B / 2 ∧ (∀ X, A ∈ X → B ∉ X → ent q.1 X ≤ N.S X - q.2) ∧
    (∀ X ∈ 𝒵, N.S X - q.2 ≤ ent q.1 X) ∧ ∀ Y, A ∉ Y → B ∉ Y → ent q.1 Y = N.S Y}

theorem adm_compact (A B : P) (𝒵 : Set (Finset P)) (N : Network P) (M : ℝ) :
    IsCompact (Adm A B 𝒵 N M) := by
  have hc : ∀ u v, Continuous fun q : (Lab P → Lab P → ℝ) × ℝ => q.1 u v := fun u v => by fun_prop
  have hcut : ∀ U : Finset (Lab P), Continuous fun q : (Lab P → Lab P → ℝ) × ℝ => cut q.1 U :=
    fun U => by
      unfold cut
      exact continuous_finset_sum _ fun u _ => continuous_finset_sum _ fun v _ => hc u v
  have hS : ∀ X, Continuous fun q : (Lab P → Lab P → ℝ) × ℝ => ent q.1 X := fun X =>
    Continuous.finset_inf'_apply (uc_ne X) fun U _ => hcut U
  have hx : ∀ X, Continuous fun q : (Lab P → Lab P → ℝ) × ℝ => N.S X - q.2 := fun X =>
    continuous_const.sub continuous_snd
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := ((fun _ _ => 0, 0) :
    (Lab P → Lab P → ℝ) × ℝ)) (b := (fun _ _ => M, N.I A B / 2))) ?_ ?_
  · unfold Adm
    simp only [Set.setOf_and, Set.setOf_forall]
    exact IsClosed.inter (isClosed_iInter fun u => isClosed_iInter fun v =>
      isClosed_eq (hc u v) (hc v u)) <| IsClosed.inter (isClosed_iInter fun u =>
      isClosed_iInter fun v => isClosed_le continuous_const (hc u v)) <| IsClosed.inter
      (isClosed_iInter fun u => isClosed_iInter fun v => isClosed_le (hc u v) continuous_const) <|
      IsClosed.inter (isClosed_le continuous_const continuous_snd) <| IsClosed.inter
      (isClosed_le continuous_snd continuous_const) <| IsClosed.inter
      (isClosed_iInter fun X => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (hS X) (hx X)) <| IsClosed.inter
      (isClosed_iInter fun X => isClosed_iInter fun _ => isClosed_le (hx X) (hS X)) <|
      isClosed_iInter fun Y => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_eq (hS Y) continuous_const
  · rintro ⟨c, x⟩ ⟨-, h1, h2, h3, h4, -⟩
    exact ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩

/-- **Small steps are enough** (Corollary E1 of the note in a general form). Suppose that from every
graph `M` with `I(A:B) > 0` one can extract some part `0 < d ≤ 1` of `g`. Then from every graph
one can extract all of `g`. `𝒵` must contain `A` and the complement of `B`. -/
theorem extraction (A B : P) (hAB : A ≠ B) (𝒵 : Set (Finset P)) (hA : {A} ∈ 𝒵)
    (hT : univ.erase B ∈ 𝒵)
    (step : ∀ M : Network P, 0 < M.I A B →
      ∃ d, 0 < d ∧ d ≤ 1 ∧ ∃ M', Down A B 𝒵 M M' (d * (M.I A B / 2)))
    (N : Network P) : ∃ N', Down A B 𝒵 N N' (N.I A B / 2) := by
  let M : ℝ := ∑ X, N.S X
  have hM : ∀ X, N.S X ≤ M := fun X =>
    Finset.single_le_sum (f := N.S) (fun X _ => S_nonneg N X) (Finset.mem_univ X)
  have M0 : 0 ≤ M := (S_nonneg N ∅).trans (hM ∅)
  -- from a graph to an admissible point
  have toAdm : ∀ N' x, 0 ≤ x → x ≤ N.I A B / 2 → Down A B 𝒵 N N' x → ∃ w, (w, x) ∈ Adm A B 𝒵 N M := by
    intro N' x x0 xg ⟨h1, h2, h3⟩
    obtain ⟨w, a1, a2, a3, a4⟩ := universal N' M M0
    refine ⟨w, a1, a2, a3, x0, xg, fun X hX hX' => (a4 X).1.trans (h1 X hX hX'), fun X hX => ?_,
      fun Y hY hY' => ?_⟩
    · exact (le_min (h2 X hX) (by linarith [hM X])).trans (a4 X).2
    · have := a4 Y
      rw [h3 Y hY hY', min_eq_left (hM Y)] at this
      exact le_antisymm this.1 this.2
  obtain ⟨w₀, hw₀⟩ := toAdm N 0 le_rfl (by linarith [N.I_nonneg A B])
    ⟨fun X _ _ => by linarith, fun X _ => by linarith, fun _ _ _ => rfl⟩
  obtain ⟨⟨w, x⟩, ⟨hs, h0, -, x0, xg, h1, h2, h3⟩, hmax⟩ :=
    (adm_compact A B 𝒵 N M).exists_isMaxOn ⟨_, hw₀⟩ continuous_snd.continuousOn
  simp only at hs h0 x0 xg h1 h2 h3
  have dn : Down A B 𝒵 N (uN w hs h0) x := by
    refine ⟨fun X a b => ?_, fun X a => ?_, fun Y a b => ?_⟩
    · rw [uN_S]; exact h1 X a b
    · rw [uN_S]; exact h2 X a
    · rw [uN_S]; exact h3 Y a b
  rcases xg.eq_or_lt with e | lt
  · exact ⟨_, e ▸ dn⟩
  exfalso
  -- mutual information after the extraction of `x`
  have hI : (uN w hs h0).I A B = N.I A B - 2 * x := by
    have cB : ∀ K : Network P, K.S {B} = K.S (univ.erase B) := fun K => by
      rw [← K.S_compl]; congr 1; ext p; simp
    have k1 := le_antisymm (dn.1 {A} (by simp) (by simp [hAB.symm])) (dn.2.1 {A} hA)
    have k2 := le_antisymm (dn.1 (univ.erase B) (by simp [hAB]) (by simp)) (dn.2.1 _ hT)
    have k3 := dn.2.2 ({A, B} : Finset P)ᶜ (by simp) (by simp)
    rw [Network.S_compl, Network.S_compl] at k3
    unfold Network.I
    rw [cB, cB N, k1, k2, k3]; ring
  obtain ⟨d, d0, d1, M', m1, m2, m3⟩ := step (uN w hs h0) (by rw [hI]; linarith)
  have hd : 0 < d * ((uN w hs h0).I A B / 2) := mul_pos d0 (by rw [hI]; linarith)
  have hd' : d * ((uN w hs h0).I A B / 2) ≤ N.I A B / 2 - x := by
    have := mul_le_mul_of_nonneg_right d1 (show 0 ≤ (uN w hs h0).I A B / 2 by rw [hI]; linarith)
    rw [hI] at this ⊢; linarith
  obtain ⟨w', hw'⟩ := toAdm M' (x + d * ((uN w hs h0).I A B / 2)) (by linarith) (by linarith)
    ⟨fun X a b => by linarith [m1 X a b, dn.1 X a b], fun X a => by linarith [m2 X a, dn.2.1 X a],
      fun Y a b => (m3 Y a b).trans (dn.2.2 Y a b)⟩
  have : x + d * ((uN w hs h0).I A B / 2) ≤ x := hmax hw'
  linarith
end
end QGE
