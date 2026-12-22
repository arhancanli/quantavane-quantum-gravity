import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import QGDefs
import QGFarkas

/-! # The local problem on the 3-cube: size repair, duality -/

namespace QG
open Finset

/-! ## Size repair with fractional sets
`Ω` is a finite set of atoms with weights `μ`; a "fractional set" is a function `Ω → [0,1]`. -/
section repair
variable {Ω : Type} [Fintype Ω]

/-- Weighted sum. -/
def E (μ f : Ω → ℝ) : ℝ := ∑ ω, μ ω * f ω

variable {μ : Ω → ℝ}

theorem E_add (f g : Ω → ℝ) : E μ (fun ω => f ω + g ω) = E μ f + E μ g := by
  simp [E, mul_add, Finset.sum_add_distrib]

theorem E_sub (f g : Ω → ℝ) : E μ (fun ω => f ω - g ω) = E μ f - E μ g := by
  simp [E, mul_sub, Finset.sum_sub_distrib]

theorem E_smul (c : ℝ) (f : Ω → ℝ) : E μ (fun ω => c * f ω) = c * E μ f := by
  simp only [E, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem E_mono (hμ : ∀ ω, 0 ≤ μ ω) {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : E μ f ≤ E μ g :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (hμ ω)

theorem E_nonneg (hμ : ∀ ω, 0 ≤ μ ω) {f : Ω → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ E μ f :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (hμ ω) (h ω)

/-- Between two fractional sets there is one of every intermediate size. -/
theorem between (l u : Ω → ℝ) (hlu : ∀ ω, l ω ≤ u ω) (s : ℝ) (h1 : E μ l ≤ s) (h2 : s ≤ E μ u) :
    ∃ m : Ω → ℝ, (∀ ω, l ω ≤ m ω) ∧ (∀ ω, m ω ≤ u ω) ∧ E μ m = s := by
  by_cases h : E μ l = E μ u
  · exact ⟨l, fun _ => le_rfl, hlu, by linarith⟩
  · have hpos : 0 < E μ u - E μ l := by
      have : E μ l < E μ u := lt_of_le_of_ne (h1.trans h2) h
      linarith
    let θ := (s - E μ l) / (E μ u - E μ l)
    have t0 : 0 ≤ θ := div_nonneg (by linarith) hpos.le
    have t1 : θ ≤ 1 := by rw [div_le_one hpos]; linarith
    refine ⟨fun ω => l ω + θ * (u ω - l ω), fun ω => ?_, fun ω => ?_, ?_⟩
    · have := mul_nonneg t0 (sub_nonneg.2 (hlu ω)); linarith
    · have := mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 (hlu ω)); nlinarith
    · rw [E_add, E_smul, E_sub]
      have : θ * (E μ u - E μ l) = s - E μ l := div_mul_cancel₀ _ hpos.ne'
      linarith

theorem fin3_a (i : Fin 3) : i + 1 + 2 = i := by fin_cases i <;> rfl
theorem fin3_b (i : Fin 3) : i + 2 + 1 = i := by fin_cases i <;> rfl
theorem fin3_c (i : Fin 3) : i + 1 + 1 = i + 2 := by fin_cases i <;> rfl
theorem fin3_d (i : Fin 3) : i + 2 + 2 = i + 1 := by fin_cases i <;> rfl
theorem fin3_sum (z : Fin 3 → ℝ) (i : Fin 3) : z 0 + z 1 + z 2 = z i + z (i + 1) + z (i + 2) := by
  fin_cases i <;> simp <;> ring_nf <;> (try rfl)

/-- Repair of sizes. `p i` are the three level-1 sets, `q k` the three level-2 sets, already nested. -/
theorem sizes (hμ : ∀ ω, 0 ≤ μ ω) (p q : Fin 3 → Ω → ℝ) (z : Fin 3 → ℝ) (hz : ∀ i, 0 ≤ z i)
    (hp : ∀ i ω, 0 ≤ p i ω) (hq : ∀ k ω, q k ω ≤ 1)
    (h1 : ∀ i ω, p i ω ≤ q (i + 1) ω) (h2 : ∀ i ω, p i ω ≤ q (i + 2) ω)
    (hZ : E μ (fun _ => 1) = z 0 + z 1 + z 2) :
    ∃ p' q' : Fin 3 → Ω → ℝ, (∀ i ω, 0 ≤ p' i ω) ∧ (∀ k ω, q' k ω ≤ 1) ∧
      (∀ i ω, p' i ω ≤ q' (i + 1) ω) ∧ (∀ i ω, p' i ω ≤ q' (i + 2) ω) ∧
      (∀ i, E μ (p' i) = z i) ∧ (∀ k, E μ (q' k) = z (k + 1) + z (k + 2)) ∧
      (∀ i, E μ (fun ω => |p' i ω - p i ω|) ≤ |E μ (p i) - z i|) ∧
      (∀ k, E μ (fun ω => |q' k ω - q k ω|) ≤ |E μ (q k) - (z (k + 1) + z (k + 2))|) := by
  have E0 : E μ (fun _ => (0 : ℝ)) = 0 := by simp [E]
  have s1 : ∀ i, ∃ m : Ω → ℝ, (∀ ω, 0 ≤ m ω) ∧ (∀ ω, m ω ≤ p i ω) ∧
      E μ m = min (E μ (p i)) (z i) := fun i =>
    between (fun _ => 0) (p i) (hp i) _ (by rw [E0]; exact le_min (E_nonneg hμ (hp i)) (hz i))
      (min_le_left _ _)
  choose p1 p10 p1p p1E using s1
  have s2 : ∀ k, ∃ m : Ω → ℝ, (∀ ω, q k ω ≤ m ω) ∧ (∀ ω, m ω ≤ 1) ∧
      E μ m = max (E μ (q k)) (z (k + 1) + z (k + 2)) := fun k =>
    between (q k) (fun _ => 1) (hq k) _ (le_max_left _ _) (max_le (E_mono hμ (hq k)) (by
      rw [hZ, fin3_sum z k]; linarith [hz k]))
  choose q1 q1q q11 q1E using s2
  have p1q1a : ∀ k ω, p1 (k + 1) ω ≤ q1 k ω := fun k ω => by
    have := h2 (k + 1) ω
    rw [fin3_a] at this
    exact (p1p _ ω).trans (this.trans (q1q k ω))
  have p1q1b : ∀ k ω, p1 (k + 2) ω ≤ q1 k ω := fun k ω => by
    have := h1 (k + 2) ω
    rw [fin3_b] at this
    exact (p1p _ ω).trans (this.trans (q1q k ω))
  have s3 : ∀ k, ∃ m : Ω → ℝ, (∀ ω, max (p1 (k + 1) ω) (p1 (k + 2) ω) ≤ m ω) ∧
      (∀ ω, m ω ≤ q1 k ω) ∧ E μ m = z (k + 1) + z (k + 2) := fun k =>
    between _ (q1 k) (fun ω => max_le (p1q1a k ω) (p1q1b k ω)) _ (by
      have a : E μ (fun ω => max (p1 (k + 1) ω) (p1 (k + 2) ω))
          ≤ E μ (fun ω => p1 (k + 1) ω + p1 (k + 2) ω) :=
        E_mono hμ fun ω => max_le (by linarith [p10 (k + 2) ω]) (by linarith [p10 (k + 1) ω])
      rw [E_add] at a
      linarith [min_le_right (E μ (p (k + 1))) (z (k + 1)), p1E (k + 1),
        min_le_right (E μ (p (k + 2))) (z (k + 2)), p1E (k + 2)])
      (by rw [q1E]; exact le_max_right _ _)
  choose q2 q2l q2u q2E using s3
  have p1q2a : ∀ i ω, p1 i ω ≤ q2 (i + 1) ω := fun i ω => by
    have := (le_max_right _ _).trans (q2l (i + 1) ω)
    rwa [fin3_a] at this
  have p1q2b : ∀ i ω, p1 i ω ≤ q2 (i + 2) ω := fun i ω => by
    have := (le_max_left _ _).trans (q2l (i + 2) ω)
    rwa [fin3_b] at this
  have s4 : ∀ i, ∃ m : Ω → ℝ, (∀ ω, p1 i ω ≤ m ω) ∧
      (∀ ω, m ω ≤ min (q2 (i + 1) ω) (q2 (i + 2) ω)) ∧ E μ m = z i := fun i =>
    between (p1 i) _ (fun ω => le_min (p1q2a i ω) (p1q2b i ω)) _
      (by rw [p1E]; exact min_le_right _ _) (by
      have a : E μ (fun ω => q2 (i + 1) ω + q2 (i + 2) ω - 1)
          ≤ E μ (fun ω => min (q2 (i + 1) ω) (q2 (i + 2) ω)) :=
        E_mono hμ fun ω => le_min (by linarith [q2u (i + 2) ω, q11 (i + 2) ω])
          (by linarith [q2u (i + 1) ω, q11 (i + 1) ω])
      rw [E_sub, E_add, hZ, q2E, q2E, fin3_a, fin3_b, fin3_c, fin3_d, fin3_sum z i] at a
      linarith)
  choose p2 p2l p2u p2E using s4
  refine ⟨p2, q2, fun i ω => (p10 i ω).trans (p2l i ω), fun k ω => (q2u k ω).trans (q11 k ω),
    fun i ω => (p2u i ω).trans (min_le_left _ _), fun i ω => (p2u i ω).trans (min_le_right _ _),
    p2E, q2E, fun i => ?_, fun k => ?_⟩
  · have a : E μ (fun ω => |p2 i ω - p i ω|) ≤ E μ (fun ω => (p2 i ω - p1 i ω) + (p i ω - p1 i ω)) :=
      E_mono hμ fun ω => abs_le.2 ⟨by linarith [p2l i ω, p1p i ω], by linarith [p2l i ω, p1p i ω]⟩
    rw [E_add, E_sub, E_sub, p2E, p1E] at a
    refine a.trans ?_
    rcases le_total (E μ (p i)) (z i) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; linarith
  · have a : E μ (fun ω => |q2 k ω - q k ω|) ≤ E μ (fun ω => (q1 k ω - q2 k ω) + (q1 k ω - q k ω)) :=
      E_mono hμ fun ω => abs_le.2 ⟨by linarith [q2u k ω, q1q k ω], by linarith [q2u k ω, q1q k ω]⟩
    rw [E_add, E_sub, E_sub, q2E, q1E] at a
    refine a.trans ?_
    rcases le_total (E μ (q k)) (z (k + 1) + z (k + 2)) with h | h
    · rw [max_eq_right h, abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left h, abs_of_nonneg (by linarith)]; linarith

/-- The complete repair: halving, then `sizes`. `np`, `nq` are the numbers `n(x)`, `r` is `D/2`. -/
theorem repair (hμ : ∀ ω, 0 ≤ μ ω) (p q : Fin 3 → Ω → ℝ) (z np nq : Fin 3 → ℝ) (r : ℝ)
    (hz : ∀ i, 0 ≤ z i)
    (hp0 : ∀ i ω, 0 ≤ p i ω) (hp1 : ∀ i ω, p i ω ≤ 1)
    (hq0 : ∀ i ω, 0 ≤ q i ω) (hq1 : ∀ i ω, q i ω ≤ 1)
    (hZ : E μ (fun _ => 1) = z 0 + z 1 + z 2)
    (hB : ∀ i, E μ (p i) + np i ≤ z i + r)
    (hA : ∀ k, E μ (fun ω => 1 - q k ω) + nq k ≤ z k + r)
    (h1 : ∀ i, E μ (fun ω => |p i ω - q (i + 1) ω|) + |np i - nq (i + 1)| ≤ z (i + 2))
    (h2 : ∀ i, E μ (fun ω => |p i ω - q (i + 2) ω|) + |np i - nq (i + 2)| ≤ z (i + 1)) :
    ∃ p' q' : Fin 3 → Ω → ℝ, (∀ i ω, 0 ≤ p' i ω) ∧ (∀ k ω, q' k ω ≤ 1) ∧
      (∀ i ω, p' i ω ≤ q' (i + 1) ω) ∧ (∀ i ω, p' i ω ≤ q' (i + 2) ω) ∧
      (∀ i, E μ (p' i) = z i) ∧ (∀ k, E μ (q' k) = z (k + 1) + z (k + 2)) ∧
      (∀ i, E μ (fun ω => |p' i ω - p i ω|) ≤ r - np i) ∧
      (∀ k, E μ (fun ω => |q' k ω - q k ω|) ≤ r - nq k) := by
  -- positive parts
  let pp : (Ω → ℝ) → (Ω → ℝ) → ℝ := fun f g => E μ (fun ω => max (f ω - g ω) 0)
  have ppE : ∀ f g : Ω → ℝ, 2 * pp f g = E μ (fun ω => |f ω - g ω|) + (E μ f - E μ g) := by
    intro f g
    rw [← E_sub, ← E_add, ← E_smul]
    congr 1; ext ω
    rcases le_total (f ω - g ω) 0 with h | h
    · rw [max_eq_right h, abs_of_nonpos h]; ring
    · rw [max_eq_left h, abs_of_nonneg h]; ring
  -- halving
  let a : Fin 3 → Ω → ℝ := fun i ω => (p i ω + min (p i ω) (min (q (i + 1) ω) (q (i + 2) ω))) / 2
  let b : Fin 3 → Ω → ℝ := fun k ω => (q k ω + max (q k ω) (max (p (k + 1) ω) (p (k + 2) ω))) / 2
  obtain ⟨p', q', c1, c2, c3, c4, c5, c6, c7, c8⟩ := sizes hμ a b z hz
    (fun i ω => by
      have : 0 ≤ min (p i ω) (min (q (i + 1) ω) (q (i + 2) ω)) :=
        le_min (hp0 _ _) (le_min (hq0 _ _) (hq0 _ _))
      simp only [a]; linarith [hp0 i ω])
    (fun k ω => by
      have : max (q k ω) (max (p (k + 1) ω) (p (k + 2) ω)) ≤ 1 :=
        max_le (hq1 _ _) (max_le (hp1 _ _) (hp1 _ _))
      simp only [b]; linarith [hq1 k ω])
    (fun i ω => by
      have e1 : min (p i ω) (min (q (i + 1) ω) (q (i + 2) ω)) ≤ q (i + 1) ω :=
        (min_le_right _ _).trans (min_le_left _ _)
      have e2 : p (i + 1 + 2) ω ≤ max (q (i + 1) ω) (max (p (i + 1 + 1) ω) (p (i + 1 + 2) ω)) :=
        (le_max_right _ _).trans (le_max_right _ _)
      rw [fin3_a] at e2
      simp only [a, b, fin3_a] at *; linarith)
    (fun i ω => by
      have e1 : min (p i ω) (min (q (i + 1) ω) (q (i + 2) ω)) ≤ q (i + 2) ω :=
        (min_le_right _ _).trans (min_le_right _ _)
      have e2 : p (i + 2 + 1) ω ≤ max (q (i + 2) ω) (max (p (i + 2 + 1) ω) (p (i + 2 + 2) ω)) :=
        (le_max_left _ _).trans (le_max_right _ _)
      rw [fin3_b] at e2
      simp only [a, b, fin3_b] at *; linarith)
    hZ
  -- cost of the halving at level 1
  have Ra : ∀ i, 2 * E μ (fun ω => p i ω - a i ω) ≤ pp (p i) (q (i + 1)) + pp (p i) (q (i + 2)) := by
    intro i
    rw [← E_smul, ← E_add]
    refine E_mono hμ fun ω => ?_
    simp only [a]
    rcases min_choice (p i ω) (min (q (i + 1) ω) (q (i + 2) ω)) with h | h
    · rw [h]; linarith [le_max_right (p i ω - q (i + 1) ω) 0, le_max_right (p i ω - q (i + 2) ω) 0]
    · rw [h]
      rcases min_choice (q (i + 1) ω) (q (i + 2) ω) with h | h <;> rw [h] <;>
      linarith [le_max_right (p i ω - q (i + 1) ω) 0, le_max_right (p i ω - q (i + 2) ω) 0,
        le_max_left (p i ω - q (i + 1) ω) 0, le_max_left (p i ω - q (i + 2) ω) 0]
  have Rb : ∀ k, 2 * E μ (fun ω => b k ω - q k ω) ≤ pp (p (k + 1)) (q k) + pp (p (k + 2)) (q k) := by
    intro k
    rw [← E_smul, ← E_add]
    refine E_mono hμ fun ω => ?_
    simp only [b]
    rcases max_choice (q k ω) (max (p (k + 1) ω) (p (k + 2) ω)) with h | h
    · rw [h]; linarith [le_max_right (p (k + 1) ω - q k ω) 0, le_max_right (p (k + 2) ω - q k ω) 0]
    · rw [h]
      rcases max_choice (p (k + 1) ω) (p (k + 2) ω) with h | h <;> rw [h] <;>
      linarith [le_max_right (p (k + 1) ω - q k ω) 0, le_max_right (p (k + 2) ω - q k ω) 0,
        le_max_left (p (k + 1) ω - q k ω) 0, le_max_left (p (k + 2) ω - q k ω) 0]
  refine ⟨p', q', c1, c2, c3, c4, c5, c6, fun i => ?_, fun k => ?_⟩
  · have t : E μ (fun ω => |p' i ω - p i ω|)
        ≤ E μ (fun ω => |p' i ω - a i ω| + (p i ω - a i ω)) := by
      refine E_mono hμ fun ω => ?_
      have ha : a i ω ≤ p i ω := by
        simp only [a]; linarith [min_le_left (p i ω) (min (q (i + 1) ω) (q (i + 2) ω))]
      have := abs_sub_le (p' i ω) (a i ω) (p i ω)
      rwa [abs_of_nonpos (by linarith : a i ω - p i ω ≤ 0), neg_sub] at this
    rw [E_add, E_sub] at t
    have r1 := Ra i
    rw [E_sub] at r1
    have k1 := ppE (p i) (q (i + 1))
    have k2 := ppE (p i) (q (i + 2))
    have A1 := hA (i + 1); have A2 := hA (i + 2)
    rw [E_sub, hZ, fin3_sum z i] at A1 A2
    have j1 := h1 i; have j2 := h2 i
    have n1 := neg_abs_le (np i - nq (i + 1)); have n2 := neg_abs_le (np i - nq (i + 2))
    have n1' := le_abs_self (np i - nq (i + 1)); have n2' := le_abs_self (np i - nq (i + 2))
    have m1 := hB i
    have x1 : 0 ≤ pp (p i) (q (i + 1)) := E_nonneg hμ fun ω => le_max_right _ _
    refine t.trans ?_
    have c := c7 i
    rcases abs_cases (E μ (a i) - z i) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at c <;> linarith
  · have t : E μ (fun ω => |q' k ω - q k ω|)
        ≤ E μ (fun ω => |q' k ω - b k ω| + (b k ω - q k ω)) := by
      refine E_mono hμ fun ω => ?_
      have hb : q k ω ≤ b k ω := by
        simp only [b]; linarith [le_max_left (q k ω) (max (p (k + 1) ω) (p (k + 2) ω))]
      have := abs_sub_le (q' k ω) (b k ω) (q k ω)
      rwa [abs_of_nonneg (by linarith : 0 ≤ b k ω - q k ω)] at this
    rw [E_add, E_sub] at t
    have r1 := Rb k
    rw [E_sub] at r1
    have k1 := ppE (p (k + 1)) (q k)
    have k2 := ppE (p (k + 2)) (q k)
    have B1 := hB (k + 1); have B2 := hB (k + 2)
    have A0 := hA k
    rw [E_sub, hZ, fin3_sum z k] at A0
    have j1 := h2 (k + 1); have j2 := h1 (k + 2)
    rw [fin3_a, fin3_c] at j1
    rw [fin3_b, fin3_d] at j2
    have n1 := neg_abs_le (np (k + 1) - nq k); have n2 := neg_abs_le (np (k + 2) - nq k)
    have n1' := le_abs_self (np (k + 1) - nq k); have n2' := le_abs_self (np (k + 2) - nq k)
    refine t.trans ?_
    have c := c8 k
    rcases abs_cases (E μ (b k) - (z (k + 1) + z (k + 2))) with ⟨h, _⟩ | ⟨h, _⟩ <;>
      rw [h] at c <;> linarith
end repair

/-! ## The cube -/

/-- Labels: vertices of the 3-cube. -/
abbrev Q := Bool × Bool × Bool
def qA : Q := (true, true, true)
def qB : Q := (false, false, false)
def bit : Fin 3 → Q → Bool
  | 0, q => q.1
  | 1, q => q.2.1
  | 2, q => q.2.2
/-- The half-cube `x_i = 1`. -/
def H (i : Fin 3) : Finset Q := univ.filter fun q => bit i q = true
theorem mem_H (i : Fin 3) (q : Q) : q ∈ H i ↔ bit i q = true := by simp [H]

/-- The 12 cube edges: a direction and the two other coordinates. -/
abbrev Ed := Fin 3 × Bool × Bool
def lo : Ed → Q
  | (0, s, t) => (false, s, t)
  | (1, s, t) => (s, false, t)
  | (2, s, t) => (s, t, false)
def hi : Ed → Q
  | (0, s, t) => (true, s, t)
  | (1, s, t) => (s, true, t)
  | (2, s, t) => (s, t, true)

/-- Indicator of a set of vertices. -/
def ind {V : Type} [DecidableEq V] (U : Finset V) (x : V) : ℝ := if x ∈ U then 1 else 0

theorem ind_nonneg {V : Type} [DecidableEq V] (U : Finset V) (x : V) : 0 ≤ ind U x := by
  unfold ind; split_ifs <;> simp
theorem ind_le_one {V : Type} [DecidableEq V] (U : Finset V) (x : V) : ind U x ≤ 1 := by
  unfold ind; split_ifs <;> simp

/-- 1 if the cube edge `e` is cut by `U`, else 0. -/
def D (e : Ed) (U : Finset Q) : ℝ := |ind U (lo e) - ind U (hi e)|

/-- The graph on the cube with weight `v e` on the edge `e`. -/
def cube (v : Ed → ℝ) (x y : Q) : ℝ :=
  ∑ e, v e * ((if x = lo e ∧ y = hi e then 1 else 0) + (if x = hi e ∧ y = lo e then 1 else 0))

theorem cube_symm (v : Ed → ℝ) (x y : Q) : cube v x y = cube v y x := by
  unfold cube
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1
  rw [add_comm]
  exact congrArg₂ (· + ·) (if_congr and_comm rfl rfl) (if_congr and_comm rfl rfl)

theorem cube_nonneg {v : Ed → ℝ} (hv : ∀ e, 0 ≤ v e) (x y : Q) : 0 ≤ cube v x y :=
  Finset.sum_nonneg fun e _ => mul_nonneg (hv e) (by split_ifs <;> norm_num)

theorem pair_sum (U : Finset Q) (a b : Q) :
    (∑ x : Q, ∑ y : Q, if x ∈ U ∧ y ∉ U then (if x = a ∧ y = b then (1 : ℝ) else 0) else 0)
      = if a ∈ U ∧ b ∉ U then 1 else 0 := by
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp
  · intro y _ hy; simp [hy]
  · simp
  · intro x _ hx; simp [hx]
  · simp

theorem cut_cube (v : Ed → ℝ) (U : Finset Q) : cut (cube v) U = ∑ e, v e * D e U := by
  rw [cut_if]
  have h : ∀ x y : Q, (if x ∈ U ∧ y ∉ U then cube v x y else 0)
      = ∑ e, v e * ((if x ∈ U ∧ y ∉ U then (if x = lo e ∧ y = hi e then (1 : ℝ) else 0) else 0)
        + (if x ∈ U ∧ y ∉ U then (if x = hi e ∧ y = lo e then (1 : ℝ) else 0) else 0)) := by
    intro x y
    unfold cube
    split_ifs with h <;> simp
  simp only [h]
  calc _ = ∑ x : Q, ∑ e, ∑ y : Q, _ := Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ e, ∑ x : Q, ∑ y : Q, _ := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [← Finset.mul_sum, Finset.sum_add_distrib]
      rw [pair_sum, pair_sum]
      congr 1
      unfold D ind
      by_cases h1 : lo e ∈ U <;> by_cases h2 : hi e ∈ U <;> simp [h1, h2]

theorem D_H (e : Ed) (i : Fin 3) : D e (H i) = if e.1 = i then 1 else 0 := by
  obtain ⟨d, s, t⟩ := e
  fin_cases d <;> fin_cases i <;> simp [D, ind, mem_H, lo, hi, bit]

/-! ## Threshold (co-area) inequality -/
section threshold
open MeasureTheory

/-- If every sharp cut `V` costs at least `s`, so does every fractional cut `h`. -/
theorem threshold (c : Q → Q → ℝ) (hc : ∀ x y, 0 ≤ c x y) (W : Q → ℝ) (hW : ∀ x, 0 ≤ W x)
    (U : Finset Q) (s : ℝ)
    (hs : ∀ V : Finset Q, qA ∈ V → qB ∉ V → s ≤ cut c V + ∑ x, W x * |ind V x - ind U x|)
    (h : Q → ℝ) (h0 : ∀ x, 0 ≤ h x) (h1 : ∀ x, h x ≤ 1) (hA : h qA = 1) (hB : h qB = 0) :
    s ≤ ∑ x, ∑ y, c x y * max (h x - h y) 0 + ∑ x, W x * |h x - ind U x| := by
  classical
  let I : ℝ → ℝ → ℝ → ℝ := fun a b => (Set.Ioc a b).indicator (fun _ => (1 : ℝ))
  have Iint : ∀ a b, Integrable (I a b) := fun a b =>
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))
  have Ival : ∀ a b, ∫ t, I a b t = max (b - a) 0 := fun a b => by
    simp only [I]
    rw [integral_indicator measurableSet_Ioc]
    simp [Measure.real, ENNReal.toReal_ofReal']
  have key : ∀ t, s * I 0 1 t ≤ ∑ x, ∑ y, c x y * I (h y) (h x) t
      + ∑ x, W x * (if x ∈ U then I (h x) 1 t else I 0 (h x) t) := by
    intro t
    by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1
    · have q := hs (univ.filter fun x => t ≤ h x) (by simp [hA, ht.2]) (by simp [hB, ht.1])
      have e : s * I 0 1 t = s := by simp [I, ht]
      rw [e]
      refine q.trans (le_of_eq ?_)
      rw [cut_if]
      congr 1
      · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        simp only [I, Set.indicator, Set.mem_Ioc, Finset.mem_filter, Finset.mem_univ, true_and,
          not_le, mul_ite, mul_one, mul_zero]
        simp only [and_comm]
      · refine Finset.sum_congr rfl fun x _ => ?_
        congr 1
        by_cases hx : x ∈ U <;> by_cases hxt : t ≤ h x <;>
          simp [I, ind, hx, hxt, ht.1, ht.2, Set.indicator, not_lt.2, not_le.1]
    · have e : s * I 0 1 t = 0 := by simp only [I, Set.indicator_of_notMem ht, mul_zero]
      rw [e]
      have Inn : ∀ a b, 0 ≤ I a b t := fun a b => Set.indicator_nonneg (fun _ _ => zero_le_one) _
      refine add_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
        mul_nonneg (hc _ _) (Inn _ _)) (Finset.sum_nonneg fun x _ => mul_nonneg (hW _) ?_)
      split_ifs <;> exact Inn _ _
  have int2 : ∀ x, Integrable (fun t => W x * (if x ∈ U then I (h x) 1 t else I 0 (h x) t)) := by
    intro x
    refine Integrable.const_mul ?_ _
    split_ifs
    · exact Iint _ _
    · exact Iint _ _
  have int1 : ∀ x y, Integrable (fun t => c x y * I (h y) (h x) t) := fun x y =>
    (Iint _ _).const_mul _
  have iA : Integrable (fun t => ∑ x, ∑ y, c x y * I (h y) (h x) t) :=
    integrable_finset_sum _ fun x _ => integrable_finset_sum _ fun y _ => int1 x y
  have iB : Integrable (fun t => ∑ x, W x * (if x ∈ U then I (h x) 1 t else I 0 (h x) t)) :=
    integrable_finset_sum _ fun x _ => int2 x
  have := integral_mono ((Iint 0 1).const_mul s) (iA.add iB) key
  simp only [Pi.add_apply] at this
  rw [integral_const_mul, Ival, integral_add iA iB,
    integral_finset_sum _ (fun x _ => integrable_finset_sum _ fun y _ => int1 x y),
    integral_finset_sum _ (fun x _ => int2 x)] at this
  refine le_trans (by simp) (this.trans (le_of_eq ?_))
  congr 1
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_finset_sum _ (fun y _ => int1 x y)]
    exact Finset.sum_congr rfl fun y _ => by rw [integral_const_mul, Ival]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_const_mul]
    congr 1
    by_cases hx : x ∈ U
    · simp only [hx, if_true, Ival, ind]
      rw [max_eq_left (by linarith [h1 x]), abs_of_nonpos (by linarith [h1 x])]; ring
    · simp only [hx, if_false, Ival, ind]
      rw [max_eq_left (by linarith [h0 x]), abs_of_nonneg (by linarith [h0 x])]
end threshold
end QG
