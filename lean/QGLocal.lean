import QGCube

/-! # The local lemma on the 3-cube (LP duality plus size repair) -/

namespace QG
open Finset

def ux : Fin 3 → Q := ![(true, false, false), (false, true, false), (false, false, true)]
def uy : Fin 3 → Q := ![(false, true, true), (true, false, true), (true, true, false)]

theorem edgeB (i : Fin 3) : lo (i, false, false) = qB ∧ hi (i, false, false) = ux i := by
  fin_cases i <;> exact ⟨rfl, rfl⟩
theorem edgeA (i : Fin 3) : lo (i, true, true) = uy i ∧ hi (i, true, true) = qA := by
  fin_cases i <;> exact ⟨rfl, rfl⟩
theorem edge1 (i : Fin 3) : ∃ e : Ed, lo e = ux i ∧ hi e = uy (i + 1) ∧ e.1 = i + 2 := by
  fin_cases i
  · exact ⟨(2, true, false), rfl, rfl, rfl⟩
  · exact ⟨(0, true, false), rfl, rfl, rfl⟩
  · exact ⟨(1, false, true), rfl, rfl, rfl⟩
theorem edge2 (i : Fin 3) : ∃ e : Ed, lo e = ux i ∧ hi e = uy (i + 2) ∧ e.1 = i + 1 := by
  fin_cases i
  · exact ⟨(1, true, false), rfl, rfl, rfl⟩
  · exact ⟨(2, false, true), rfl, rfl, rfl⟩
  · exact ⟨(0, false, true), rfl, rfl, rfl⟩
theorem ux_ne (i : Fin 3) : ux i ≠ qA ∧ ux i ≠ qB := by fin_cases i <;> exact ⟨by decide, by decide⟩
theorem uy_ne (i : Fin 3) : uy i ≠ qA ∧ uy i ≠ qB := by fin_cases i <;> exact ⟨by decide, by decide⟩

/-- A family that is monotone along cube edges with the prescribed increments satisfies the
corresponding directed distance bound for all pairs of labels. -/
theorem cube_dist {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (h : Q → Ω → ℝ)
    (z : Fin 3 → ℝ) (mono : ∀ e ω, h (lo e) ω ≤ h (hi e) ω)
    (sz : ∀ e, E μ (h (hi e)) - E μ (h (lo e)) = z e.1) (x y : Q) :
    E μ (fun ω => max (h x ω - h y ω) 0) ≤ ∑ i, z i * (if x ∈ H i ∧ y ∉ H i then 1 else 0) := by
  let pp : Q → Q → ℝ := fun x y => E μ (fun ω => max (h x ω - h y ω) 0)
  have tri : ∀ x y w, pp x w ≤ pp x y + pp y w := by
    intro x y w
    simp only [pp]
    rw [← E_add]
    refine E_mono hμ fun ω => max_le ?_ ?_
    · linarith [le_max_left (h x ω - h y ω) 0, le_max_left (h y ω - h w ω) 0]
    · linarith [le_max_right (h x ω - h y ω) 0, le_max_right (h y ω - h w ω) 0]
  have up : ∀ e, pp (hi e) (lo e) ≤ z e.1 := by
    intro e
    rw [← sz e, ← E_sub]
    exact E_mono hμ fun ω => max_le le_rfl (sub_nonneg.2 (mono e ω))
  have dn : ∀ e, pp (lo e) (hi e) ≤ 0 := by
    intro e
    have : E μ (fun _ => (0 : ℝ)) = 0 := by simp [E]
    rw [← this]
    exact E_mono hμ fun ω => max_le (sub_nonpos.2 (mono e ω)) le_rfl
  have rf : ∀ x, pp x x ≤ 0 := fun x => by simp [pp, E]
  have s0 : ∀ a a' s t, pp (a, s, t) (a', s, t) ≤ z 0 * (if a = true ∧ a' ≠ true then 1 else 0) := by
    intro a a' s t
    cases a <;> cases a' <;> simp
    · exact rf _
    · exact dn (0, s, t)
    · exact up (0, s, t)
    · exact rf _
  have s1 : ∀ a a' s t, pp (s, a, t) (s, a', t) ≤ z 1 * (if a = true ∧ a' ≠ true then 1 else 0) := by
    intro a a' s t
    cases a <;> cases a' <;> simp
    · exact rf _
    · exact dn (1, s, t)
    · exact up (1, s, t)
    · exact rf _
  have s2 : ∀ a a' s t, pp (s, t, a) (s, t, a') ≤ z 2 * (if a = true ∧ a' ≠ true then 1 else 0) := by
    intro a a' s t
    cases a <;> cases a' <;> simp
    · exact rf _
    · exact dn (2, s, t)
    · exact up (2, s, t)
    · exact rf _
  obtain ⟨a, b, c⟩ := x
  obtain ⟨a', b', c'⟩ := y
  have t1 := tri (a, b, c) (a', b, c) (a', b', c')
  have t2 := tri (a', b, c) (a', b', c) (a', b', c')
  have u0 := s0 a a' b c
  have u1 := s1 b b' a' c
  have u2 := s2 c c' a' b'
  rw [Fin.sum_univ_three]
  simp only [mem_H, bit]
  change pp (a, b, c) (a', b', c') ≤ _
  linarith

/-- The fractional labelling of the cube built from the six repaired sets. -/
def lift {Ω : Type} (p q : Fin 3 → Ω → ℝ) : Q → Ω → ℝ
  | (false, false, false), _ => 0
  | (true, true, true), _ => 1
  | (true, false, false), ω => p 0 ω
  | (false, true, false), ω => p 1 ω
  | (false, false, true), ω => p 2 ω
  | (false, true, true), ω => q 0 ω
  | (true, false, true), ω => q 1 ω
  | (true, true, false), ω => q 2 ω

/-- The inequality opposite to the one a Farkas certificate would give. -/
theorem dual_ineq {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    (c : Q → Q → ℝ) (hc : ∀ x y, 0 ≤ c x y) (W : Q → ℝ) (hW : ∀ x, 0 ≤ W x) (g : ℝ)
    (U : ι₁ → Finset Q) (hU : ∀ i, qA ∈ U i ∧ qB ∉ U i)
    (V : ι₂ → Finset Q) (hV : ∀ i, qA ∉ V i ∧ qB ∉ V i)
    (F : Finset Q → ℝ)
    (hF : ∀ U V : Finset Q, qA ∈ V → qB ∉ V → F U ≤ cut c V + ∑ x, W x * |ind V x - ind U x|)
    (hg : 2 * g ≤ F {qA} + F ({qB}ᶜ) - ∑ x, W x * ind ({qA, qB}ᶜ) x)
    (y : ι₁ → ℝ) (y0 : ∀ i, 0 ≤ y i) (m : ι₂ → ℝ) (m0 : ∀ i, 0 ≤ m i)
    (z : Fin 3 → ℝ) (z0 : ∀ i, 0 ≤ z i)
    (hd : ∀ e : Ed, ∑ i, y i * D e (U i) + ∑ j, m j * D e (V j) ≤ z e.1) :
    ∑ i, y i * F (U i) + ∑ j, m j * (∑ x, W x * ind (V j) x) + (z 0 + z 1 + z 2 - ∑ i, y i) * g
      ≤ ∑ i, z i * cut c (H i) := by
  classical
  set Y : ℝ := ∑ i, y i with hY
  let r : ℝ := (z 0 + z 1 + z 2 - Y) / 2
  let n : Q → ℝ := fun x => ∑ j, m j * ind (V j) x
  let T : Q → ℝ := fun x => ∑ i, y i * ind (U i) x
  have n0 : ∀ x, 0 ≤ n x := fun x => Finset.sum_nonneg fun j _ => mul_nonneg (m0 j) (ind_nonneg _ _)
  have nA : n qA = 0 := Finset.sum_eq_zero fun j _ => by simp [ind, (hV j).1]
  have nB : n qB = 0 := Finset.sum_eq_zero fun j _ => by simp [ind, (hV j).2]
  have TA : T qA = Y := Finset.sum_congr rfl fun i _ => by simp [ind, (hU i).1]
  have TB : T qB = 0 := Finset.sum_eq_zero fun i _ => by simp [ind, (hU i).2]
  have nabs : ∀ e, |n (lo e) - n (hi e)| ≤ ∑ j, m j * D e (V j) := by
    intro e
    simp only [n]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    rw [← mul_sub, abs_mul, abs_of_nonneg (m0 j)]; rfl
  have Tabs : ∀ e, |T (lo e) - T (hi e)| ≤ ∑ i, y i * D e (U i) := by
    intro e
    simp only [T]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    rw [← mul_sub, abs_mul, abs_of_nonneg (y0 j)]; rfl
  -- the chain from B and the chain from A
  have chB : ∀ i, T (ux i) + n (ux i) ≤ z i := by
    intro i
    have h1 := hd (i, false, false)
    have h2 := nabs (i, false, false)
    have h3 := Tabs (i, false, false)
    rw [(edgeB i).1, (edgeB i).2] at h2 h3
    rw [nB] at h2; rw [TB] at h3
    linarith [neg_abs_le (0 - n (ux i)), neg_abs_le (0 - T (ux i))]
  have chA : ∀ k, (Y - T (uy k)) + n (uy k) ≤ z k := by
    intro k
    have h1 := hd (k, true, true)
    have h2 := nabs (k, true, true)
    have h3 := Tabs (k, true, true)
    rw [(edgeA k).1, (edgeA k).2] at h2 h3
    rw [nA] at h2; rw [TA] at h3
    linarith [le_abs_self (n (uy k) - 0), neg_abs_le (T (uy k) - Y)]
  have r0 : 0 ≤ r := by
    obtain ⟨e, e1, e2, e3⟩ := edge1 0
    have h1 := hd e
    have h3 := Tabs e
    rw [e1, e2] at h3
    rw [e3] at h1
    have h4 : 0 ≤ ∑ j, m j * D e (V j) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (m0 j) (abs_nonneg _)
    have a1 := chB 0
    have a2 := chA (0 + 1)
    have a3 := n0 (ux 0)
    have a4 := n0 (uy (0 + 1))
    have a5 := neg_abs_le (T (ux 0) - T (uy (0 + 1)))
    have e01 : (0 + 1 : Fin 3) = 1 := rfl
    have e02 : (0 + 2 : Fin 3) = 2 := rfl
    rw [e01] at a2 a4 a5 h3
    rw [e02] at h1
    have : 0 ≤ z 0 + z 1 + z 2 - Y := by linarith
    simp only [r]; linarith
  -- the atoms: the given sets, and two extra atoms of weight r
  let μ : Option (Option ι₁) → ℝ := fun ω => match ω with
    | none => r
    | some none => r
    | some (some i) => y i
  let S : Option (Option ι₁) → Finset Q := fun ω => match ω with
    | none => {qA}
    | some none => {qB}ᶜ
    | some (some i) => U i
  have hμ : ∀ ω, 0 ≤ μ ω := by
    rintro (_ | _ | i)
    · exact r0
    · exact r0
    · exact y0 i
  have EE : ∀ f : Option (Option ι₁) → ℝ,
      E μ f = r * f none + (r * f (some none) + ∑ i, y i * f (some (some i))) := by
    intro f
    simp only [E, Fintype.sum_option, μ]
  have hmid : ∀ e : Ed, lo e ≠ qA → lo e ≠ qB → hi e ≠ qA → hi e ≠ qB →
      E μ (fun ω => |ind (S ω) (lo e) - ind (S ω) (hi e)|) + |n (lo e) - n (hi e)| ≤ z e.1 := by
    intro e a1 a2 a3 a4
    rw [EE]
    have : r * |ind (S none) (lo e) - ind (S none) (hi e)| = 0 := by simp [S, ind, a1, a3]
    rw [this]
    have : r * |ind (S (some none)) (lo e) - ind (S (some none)) (hi e)| = 0 := by
      simp [S, ind, a2, a4]
    rw [this]
    have h1 := hd e
    have h2 := nabs e
    simp only [D, S] at *
    linarith
  obtain ⟨p', q', c1, c2, c3, c4, c5, c6, c7, c8⟩ := repair hμ
    (fun i ω => ind (S ω) (ux i)) (fun k ω => ind (S ω) (uy k)) z (fun i => n (ux i))
    (fun k => n (uy k)) r z0 (fun _ _ => ind_nonneg _ _) (fun _ _ => ind_le_one _ _)
    (fun _ _ => ind_nonneg _ _) (fun _ _ => ind_le_one _ _)
    (by rw [EE]; simp only [mul_one, r, ← hY]; ring)
    (fun i => by
      rw [EE]
      have h1 : ind (S none) (ux i) = 0 := by simp [S, ind, (ux_ne i).1]
      have h2 : ind (S (some none)) (ux i) = 1 := by simp [S, ind, (ux_ne i).2]
      rw [h1, h2]
      have := chB i
      simp only [T] at this
      simp only [S]
      linarith)
    (fun k => by
      rw [EE]
      have h1 : ind (S none) (uy k) = 0 := by simp [S, ind, (uy_ne k).1]
      have h2 : ind (S (some none)) (uy k) = 1 := by simp [S, ind, (uy_ne k).2]
      rw [h1, h2]
      have := chA k
      simp only [T] at this
      simp only [S, mul_sub, mul_one, Finset.sum_sub_distrib, ← hY]
      linarith)
    (fun i => by
      obtain ⟨e, e1, e2, e3⟩ := edge1 i
      have := hmid e (e1 ▸ (ux_ne i).1) (e1 ▸ (ux_ne i).2) (e2 ▸ (uy_ne _).1) (e2 ▸ (uy_ne _).2)
      rwa [e1, e2, e3] at this)
    (fun i => by
      obtain ⟨e, e1, e2, e3⟩ := edge2 i
      have := hmid e (e1 ▸ (ux_ne i).1) (e1 ▸ (ux_ne i).2) (e2 ▸ (uy_ne _).1) (e2 ▸ (uy_ne _).2)
      rwa [e1, e2, e3] at this)
  -- the repaired fractional labelling
  let h : Q → Option (Option ι₁) → ℝ := lift p' q'
  have E1 : E μ (fun _ => (1 : ℝ)) = z 0 + z 1 + z 2 := by
    rw [EE]; simp only [mul_one, r, ← hY]; ring
  have E0 : E μ (fun _ => (0 : ℝ)) = 0 := by simp [E]
  have p01 : ∀ ω, p' 0 ω ≤ q' 1 ω := c3 0
  have p12 : ∀ ω, p' 1 ω ≤ q' 2 ω := c3 1
  have p20 : ∀ ω, p' 2 ω ≤ q' 0 ω := c3 2
  have p02 : ∀ ω, p' 0 ω ≤ q' 2 ω := c4 0
  have p10 : ∀ ω, p' 1 ω ≤ q' 0 ω := c4 1
  have p21 : ∀ ω, p' 2 ω ≤ q' 1 ω := c4 2
  have Q0 : E μ (q' 0) = z 1 + z 2 := c6 0
  have Q1 : E μ (q' 1) = z 2 + z 0 := c6 1
  have Q2 : E μ (q' 2) = z 0 + z 1 := c6 2
  have mono : ∀ e ω, h (lo e) ω ≤ h (hi e) ω := by
    rintro ⟨d, s, t⟩ ω
    fin_cases d <;> cases s <;> cases t
    · exact c1 0 ω
    · exact p21 ω
    · exact p12 ω
    · exact c2 0 ω
    · exact c1 1 ω
    · exact p20 ω
    · exact p02 ω
    · exact c2 1 ω
    · exact c1 2 ω
    · exact p10 ω
    · exact p01 ω
    · exact c2 2 ω
  have sz : ∀ e, E μ (h (hi e)) - E μ (h (lo e)) = z e.1 := by
    have P0 := c5 0; have P1 := c5 1; have P2 := c5 2
    rintro ⟨d, s, t⟩
    fin_cases d <;> cases s <;> cases t
    · change E μ (p' 0) - E μ (fun _ => (0 : ℝ)) = z 0; linarith
    · change E μ (q' 1) - E μ (p' 2) = z 0; linarith
    · change E μ (q' 2) - E μ (p' 1) = z 0; linarith
    · change E μ (fun _ => (1 : ℝ)) - E μ (q' 0) = z 0; linarith
    · change E μ (p' 1) - E μ (fun _ => (0 : ℝ)) = z 1; linarith
    · change E μ (q' 0) - E μ (p' 2) = z 1; linarith
    · change E μ (q' 2) - E μ (p' 0) = z 1; linarith
    · change E μ (fun _ => (1 : ℝ)) - E μ (q' 1) = z 1; linarith
    · change E μ (p' 2) - E μ (fun _ => (0 : ℝ)) = z 2; linarith
    · change E μ (q' 0) - E μ (p' 1) = z 2; linarith
    · change E μ (q' 1) - E μ (p' 0) = z 2; linarith
    · change E μ (fun _ => (1 : ℝ)) - E μ (q' 2) = z 2; linarith
  have h01 : ∀ x ω, 0 ≤ h x ω ∧ h x ω ≤ 1 := by
    have p1 : ∀ i ω, p' i ω ≤ 1 := fun i ω => (c3 i ω).trans (c2 _ ω)
    have q0 : ∀ k ω, 0 ≤ q' k ω := fun k ω => by
      have := (c1 (k + 2) ω).trans (c3 (k + 2) ω)
      rwa [fin3_b] at this
    rintro ⟨a, b, c⟩ ω
    cases a <;> cases b <;> cases c
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨c1 2 ω, p1 2 ω⟩
    · exact ⟨c1 1 ω, p1 1 ω⟩
    · exact ⟨q0 0 ω, c2 0 ω⟩
    · exact ⟨c1 0 ω, p1 0 ω⟩
    · exact ⟨q0 1 ω, c2 1 ω⟩
    · exact ⟨q0 2 ω, c2 2 ω⟩
    · exact ⟨zero_le_one, le_rfl⟩
  -- total change at each label
  have SA : ∀ ω, qA ∈ S ω := by
    rintro (_ | _ | i)
    · simp [S]
    · simp [S, qA, qB]
    · exact (hU i).1
  have SB : ∀ ω, qB ∉ S ω := by
    rintro (_ | _ | i)
    · simp [S, qA, qB]
    · simp [S]
    · exact (hU i).2
  have cost : ∀ x, E μ (fun ω => |h x ω - ind (S ω) x|) ≤ r * ind ({qA, qB}ᶜ) x - n x := by
    have cx : ∀ i, r - n (ux i) = r * ind ({qA, qB}ᶜ) (ux i) - n (ux i) := fun i => by
      simp [ind, ux_ne i]
    have cy : ∀ i, r - n (uy i) = r * ind ({qA, qB}ᶜ) (uy i) - n (uy i) := fun i => by
      simp [ind, uy_ne i]
    rintro ⟨a, b, c⟩
    cases a <;> cases b <;> cases c
    · change E μ (fun ω => |0 - ind (S ω) qB|) ≤ r * ind ({qA, qB}ᶜ) qB - n qB
      rw [nB]; simp [ind, SB, E]
    · exact (c7 2).trans (cx 2).le
    · exact (c7 1).trans (cx 1).le
    · exact (c8 0).trans (cy 0).le
    · exact (c7 0).trans (cx 0).le
    · exact (c8 1).trans (cy 1).le
    · exact (c8 2).trans (cy 2).le
    · change E μ (fun ω => |1 - ind (S ω) qA|) ≤ r * ind ({qA, qB}ᶜ) qA - n qA
      rw [nA]; simp [ind, SA, E]
  -- integrate the threshold inequality
  have main : E μ (fun ω => F (S ω)) ≤ E μ (fun ω =>
      ∑ x, ∑ y, c x y * max (h x ω - h y ω) 0 + ∑ x, W x * |h x ω - ind (S ω) x|) :=
    E_mono hμ fun ω => threshold c hc W hW (S ω) (F (S ω)) (hF (S ω)) (fun x => h x ω)
      (fun x => (h01 x ω).1) (fun x => (h01 x ω).2) rfl rfl
  rw [E_add] at main
  have e1 : E μ (fun ω => ∑ x, ∑ y, c x y * max (h x ω - h y ω) 0)
      = ∑ x, ∑ y, c x y * E μ (fun ω => max (h x ω - h y ω) 0) := by
    simp only [E, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun ω _ => by ring
  have e2 : E μ (fun ω => ∑ x, W x * |h x ω - ind (S ω) x|)
      = ∑ x, W x * E μ (fun ω => |h x ω - ind (S ω) x|) := by
    simp only [E, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun ω _ => by ring
  have b1 : ∑ x, ∑ y, c x y * E μ (fun ω => max (h x ω - h y ω) 0) ≤ ∑ i, z i * cut c (H i) := by
    calc _ ≤ ∑ x, ∑ y, c x y * ∑ i, z i * (if x ∈ H i ∧ y ∉ H i then 1 else 0) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (cube_dist hμ h z mono sz x y) (hc x y)
      _ = ∑ x, ∑ i, ∑ y, z i * (if x ∈ H i ∧ y ∉ H i then c x y else 0) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [cut_if]
          simp only [Finset.mul_sum]
  have b2 : ∑ x, W x * E μ (fun ω => |h x ω - ind (S ω) x|)
      ≤ r * (∑ x, W x * ind ({qA, qB}ᶜ) x) - ∑ j, m j * (∑ x, W x * ind (V j) x) := by
    calc _ ≤ ∑ x, W x * (r * ind ({qA, qB}ᶜ) x - n x) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (cost x) (hW x)
      _ = _ := by
          have : ∑ j, m j * (∑ x, W x * ind (V j) x) = ∑ x, W x * n x := by
            simp only [n, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => by ring
          rw [this, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun x _ => by ring
  rw [e1, e2, EE] at main
  have hg' := mul_le_mul_of_nonneg_left hg r0
  have hr : (z 0 + z 1 + z 2 - Y) * g = r * (2 * g) := by simp only [r]; ring
  simp only [S] at main
  rw [hr]
  linarith

/-- The local lemma: new weights on the cube satisfying (1), (2), (3) of the paper proof. -/
theorem cube_lemma (c : Q → Q → ℝ) (hc : ∀ x y, 0 ≤ c x y) (W : Q → ℝ) (hW : ∀ x, 0 ≤ W x)
    (g : ℝ)
    (hg : ∀ V V' : Finset Q, qA ∈ V → qB ∉ V → qA ∈ V' → qB ∉ V' →
      2 * g ≤ (cut c V + ∑ x, W x * |ind V x - ind {qA} x|)
        + (cut c V' + ∑ x, W x * |ind V' x - ind ({qB}ᶜ) x|) - ∑ x, W x * ind ({qA, qB}ᶜ) x) :
    ∃ c' : Q → Q → ℝ, (∀ x y, c' x y = c' y x) ∧ (∀ x y, 0 ≤ c' x y) ∧
      (∀ U : Finset Q, qA ∈ U → qB ∉ U → ∃ V : Finset Q, qA ∈ V ∧ qB ∉ V ∧
        cut c V + ∑ x, W x * |ind V x - ind U x| - g ≤ cut c' U) ∧
      (∀ V : Finset Q, qA ∉ V → qB ∉ V → ∑ x, W x * ind V x ≤ cut c' V) ∧
      (∀ i, cut c' (H i) ≤ cut c (H i) - g) := by
  classical
  let 𝒱 : Finset (Finset Q) := univ.filter fun V => qA ∈ V ∧ qB ∉ V
  have h𝒱 : 𝒱.Nonempty := ⟨{qA}, Finset.mem_filter.2 ⟨Finset.mem_univ _, by decide, by decide⟩⟩
  let G : Finset Q → Finset Q → ℝ := fun U V => cut c V + ∑ x, W x * |ind V x - ind U x|
  let F : Finset Q → ℝ := fun U => 𝒱.inf' h𝒱 (G U)
  have F1 : ∀ U V : Finset Q, qA ∈ V → qB ∉ V → F U ≤ G U V := fun U V h1 h2 =>
    Finset.inf'_le _ (by simp [𝒱, h1, h2])
  have F2 : ∀ U, ∃ V : Finset Q, qA ∈ V ∧ qB ∉ V ∧ G U V = F U := fun U => by
    obtain ⟨V, hV, e⟩ := Finset.exists_mem_eq_inf' h𝒱 (G U)
    simp only [𝒱, Finset.mem_filter, Finset.mem_univ, true_and] at hV
    exact ⟨V, hV.1, hV.2, e.symm⟩
  have hgF : 2 * g ≤ F {qA} + F ({qB}ᶜ) - ∑ x, W x * ind ({qA, qB}ᶜ) x := by
    obtain ⟨V, a1, a2, a3⟩ := F2 {qA}
    obtain ⟨V', b1, b2, b3⟩ := F2 ({qB}ᶜ)
    rw [← a3, ← b3]
    exact hg V V' a1 a2 b1 b2
  obtain ⟨v, v0, hv⟩ := farkas
    (ι := {U : Finset Q // qA ∈ U ∧ qB ∉ U} ⊕ ({V : Finset Q // qA ∉ V ∧ qB ∉ V} ⊕ Fin 3))
    (κ := Ed)
    (fun s e => match s with
      | .inl U => D e U.1
      | .inr (.inl V) => D e V.1
      | .inr (.inr i) => - D e (H i))
    (fun s => match s with
      | .inl U => F U.1 - g
      | .inr (.inl V) => ∑ x, W x * ind V.1 x
      | .inr (.inr i) => g - cut c (H i)) (by
      intro y y0 hy
      have key := dual_ineq c hc W hW g (fun U : {U : Finset Q // qA ∈ U ∧ qB ∉ U} => U.1)
        (fun U => U.2) (fun V : {V : Finset Q // qA ∉ V ∧ qB ∉ V} => V.1) (fun V => V.2) F F1 hgF
        (fun U => y (.inl U)) (fun _ => y0 _) (fun V => y (.inr (.inl V))) (fun _ => y0 _)
        (fun i => y (.inr (.inr i))) (fun _ => y0 _) (by
          intro e
          have := hy e
          rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at this
          simp only [D_H, mul_neg, mul_ite, mul_one, mul_zero, Finset.sum_neg_distrib,
            Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
          linarith)
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [Fin.sum_univ_three (fun i => y (.inr (.inr i)))]
      linarith)
  have comm : ∀ U, cut (cube v) U = ∑ e, D e U * v e := fun U => by
    rw [cut_cube]; exact Finset.sum_congr rfl fun e _ => mul_comm _ _
  refine ⟨cube v, cube_symm v, cube_nonneg v0, fun U h1 h2 => ?_, fun V h1 h2 => ?_, fun i => ?_⟩
  · obtain ⟨V, a1, a2, a3⟩ := F2 U
    refine ⟨V, a1, a2, ?_⟩
    have := hv (.inl ⟨U, h1, h2⟩)
    rw [comm]
    change G U V - g ≤ _
    rw [a3]; exact this
  · rw [comm]; exact hv (.inr (.inl ⟨V, h1, h2⟩))
  · have := hv (.inr (.inr i))
    rw [comm]
    simp only [neg_mul, Finset.sum_neg_distrib] at this
    linarith
end QG
