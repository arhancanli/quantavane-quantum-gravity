import Mathlib.Analysis.Convex.Slope
import QGStar

/-! # The majorisation test and star graphs (Theorem "startest") -/

namespace QGStar
open Finset QG

/-- A concave function on `[0,Y]` tested against weights `q_i` at the points `t_i`: it is enough to
test the functions `t ↦ (t - u)₊`, `u ∈ [0,Y]`, and the linear functions. -/
theorem concave_test {ι : Type} (s : Finset ι) (q t : ι → ℝ) (Y : ℝ)
    (ht : ∀ i ∈ s, t i ∈ Set.Icc 0 Y) (h0 : ∑ i ∈ s, q i = 0)
    (hF : ∀ u ∈ Set.Icc 0 Y, ∑ i ∈ s, q i * max (t i - u) 0 ≤ 0)
    (h : ℝ → ℝ) (hc : ConcaveOn ℝ (Set.Icc 0 Y) h)
    (h1 : ∑ i ∈ s, q i * t i = 0 ∨
      (∑ i ∈ s, q i * t i ≤ 0 ∧ AntitoneOn h (Set.Icc 0 Y))) :
    0 ≤ ∑ i ∈ s, q i * h (t i) := by
  classical
  have three : ∀ b ∈ Set.Icc 0 Y, ∀ a ∈ Set.Icc 0 Y, b < a → ∀ u ∈ Set.Icc 0 Y, a ≤ u →
      h u ≤ h a + (h a - h b) / (a - b) * (u - a) := by
    intro b hb a _ hba u hu hau
    rcases hau.eq_or_lt with rfl | hau
    · simp
    · have := hc.slope_anti_adjacent hb hu hba hau
      rw [div_le_iff₀ (by linarith)] at this
      linarith
  have key : ∀ T : Finset ℝ, T.Nonempty → (∀ x ∈ T, x ∈ Set.Icc 0 Y) → ∀ a ∈ Set.Icc 0 Y,
      (∀ x ∈ T, x < a) → ∃ L : ℝ → ℝ, 0 ≤ ∑ i ∈ s, q i * L (t i) ∧ (∀ x ∈ T, L x = h x) ∧
        ∃ m : ℝ, ∀ u, a ≤ u → L u = h a + m * (u - a) ∧
          (u ∈ Set.Icc 0 Y → h u ≤ h a + m * (u - a)) := by
    intro T
    induction T using Finset.induction_on_max with
    | empty => intro hT; exact absurd hT (by simp)
    | insert b T hbT ih =>
      intro _ hT a ha hTa
      have hb : b ∈ Set.Icc 0 Y := hT b (mem_insert_self _ _)
      have hba : b < a := hTa b (mem_insert_self _ _)
      have hd : 0 < a - b := sub_pos.2 hba
      have hm' : (h a - h b) / (a - b) * (a - b) = h a - h b := div_mul_cancel₀ _ hd.ne'
      have h3 := three b hb a ha hba
      have hneg : AntitoneOn h (Set.Icc 0 Y) → (h a - h b) / (a - b) ≤ 0 := fun h2 =>
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (h2 hb ha hba.le)) hd.le
      generalize (h a - h b) / (a - b) = m' at hm' h3 hneg
      rcases T.eq_empty_or_nonempty with rfl | hne
      · refine ⟨fun u => h a + m' * (u - a), ?_, ?_, m', fun u hu => ⟨rfl, fun hu' => h3 u hu' hu⟩⟩
        · have : ∑ i ∈ s, q i * (h a + m' * (t i - a))
              = (h a - m' * a) * ∑ i ∈ s, q i + m' * ∑ i ∈ s, q i * t i := by
            rw [mul_sum, mul_sum, ← sum_add_distrib]
            exact sum_congr rfl fun i _ => by ring
          simp only [this, h0, mul_zero, zero_add]
          rcases h1 with h1 | ⟨h1, h2⟩
          · rw [h1, mul_zero]
          · have := mul_nonneg (neg_nonneg.2 (hneg h2)) (neg_nonneg.2 h1)
            linarith
        · intro x hx
          have hx : x = b := by simpa using hx
          change h a + m' * (x - a) = h x
          rw [hx]
          linear_combination -hm'
      · obtain ⟨L, L0, LT, m, hm⟩ := ih hne (fun x hx => hT x (mem_insert_of_mem hx)) b hb hbT
        have hma := (hm a hba.le).2 ha
        have hk : 0 ≤ m - m' := by
          by_contra hcon
          push Not at hcon
          have := mul_pos (by linarith : 0 < m' - m) hd
          nlinarith
        refine ⟨fun u => L u - (m - m') * max (u - b) 0, ?_, ?_, m',
          fun u hu => ⟨?_, fun hu' => h3 u hu' hu⟩⟩
        · have : ∑ i ∈ s, q i * (L (t i) - (m - m') * max (t i - b) 0)
              = ∑ i ∈ s, q i * L (t i) - (m - m') * ∑ i ∈ s, q i * max (t i - b) 0 := by
            rw [mul_sum, ← sum_sub_distrib]
            exact sum_congr rfl fun i _ => by ring
          simp only [this]
          have := mul_nonpos_of_nonneg_of_nonpos hk (hF b hb)
          linarith
        · intro x hx
          change L x - (m - m') * max (x - b) 0 = h x
          rcases mem_insert.1 hx with hx | hx
          · rw [hx, sub_self, max_self, mul_zero, sub_zero, (hm b le_rfl).1]; ring
          · have := hbT x hx
            rw [max_eq_right (by linarith), LT x hx]; ring
        · change L u - (m - m') * max (u - b) 0 = h a + m' * (u - a)
          rw [(hm u (by linarith)).1, max_eq_left (by linarith)]
          linear_combination hm'
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hT : (s.image t).Nonempty := hs.image t
  obtain ⟨i₀, hi₀, ha⟩ := mem_image.1 ((s.image t).max'_mem hT)
  have hle : ∀ i ∈ s, t i ≤ t i₀ := fun i hi => by
    rw [ha]; exact le_max' _ _ (mem_image_of_mem t hi)
  rcases ((s.image t).erase (t i₀)).eq_empty_or_nonempty with he | hne
  · have k : ∀ i ∈ s, q i * h (t i) = q i * h (t i₀) := fun i hi => by
      by_cases x : t i = t i₀
      · rw [x]
      · have : t i ∈ (s.image t).erase (t i₀) := mem_erase.2 ⟨x, mem_image_of_mem t hi⟩
        rw [he] at this
        simp at this
    rw [sum_congr rfl k, ← sum_mul, h0, zero_mul]
  · obtain ⟨L, L0, LT, m, hm⟩ := key _ hne (fun x hx => by
      obtain ⟨i, hi, rfl⟩ := mem_image.1 (mem_of_mem_erase hx); exact ht i hi) (t i₀) (ht _ hi₀)
      (fun x hx => by
        obtain ⟨h2, h3⟩ := mem_erase.1 hx
        obtain ⟨i, hi, rfl⟩ := mem_image.1 h3
        exact lt_of_le_of_ne (hle i hi) h2)
    refine L0.trans_eq (sum_congr rfl fun i hi => ?_)
    by_cases x : t i = t i₀
    · rw [x, (hm _ le_rfl).1]; ring
    · rw [LT (t i) (mem_erase.2 ⟨x, mem_image_of_mem t hi⟩)]

section
variable {P : Type} [Fintype P] [DecidableEq P]

/-- **The test for `(c,o)`**: `∑_J q_J h(y(J)) ≥ 0` for all `y ≥ 0` on `M` and all `h` that are
concave on `[0,Y]`, `Y = y(M)`. Here `q_J` is the coefficient of the region `cJ`. -/
def PassesTest (e : Finset P → ℝ) (c o : P) : Prop :=
  ∀ y : P → ℝ, (∀ i ∈ rest c o, 0 ≤ y i) → ∀ h : ℝ → ℝ,
    ConcaveOn ℝ (Set.Icc 0 (∑ i ∈ rest c o, y i)) h →
      0 ≤ ∑ J ∈ (rest c o).powerset, coef e (insert c J) * h (∑ i ∈ J, y i)

/-- `e ≥ 0` on all star graphs. -/
def StarNonneg (e : Finset P → ℝ) : Prop :=
  ∀ (l : P → ℝ) (hl : ∀ p, 0 ≤ l p), 0 ≤ QG.val e (starGraph l hl)

/-- `e` vanishes on the Bell vectors of all pairs of parties. -/
def Superbalanced (e : Finset P → ℝ) : Prop := ∀ p q : P, p ≠ q → QG.val e (bell p q) = 0

theorem Valid.starNonneg {e : Finset P → ℝ} (he : Valid e) : StarNonneg e := fun _ _ => he _

/-- A Bell pair is a star graph with two legs of weight 1. -/
theorem bell_star {A B : P} (h : A ≠ B) (X : Finset P) : (bell A B).S X
    = (starGraph (fun p => if p = A ∨ p = B then 1 else 0) (fun p => by split_ifs <;> simp)).S X
    := by
  have k : ∀ Z : Finset P, (∑ p ∈ Z, if p = A ∨ p = B then (1 : ℝ) else 0)
      = (if A ∈ Z then 1 else 0) + (if B ∈ Z then 1 else 0) := fun Z => by
    rw [← sum_ite_eq' Z A (fun _ => (1 : ℝ)), ← sum_ite_eq' Z B (fun _ => (1 : ℝ)),
      ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    by_cases a : p = A
    · subst a; simp [h]
    · simp [a]
  rw [bell_S h, star_S, k, k]
  by_cases a : A ∈ X <;> by_cases b : B ∈ X <;> simp [a, b]

theorem StarNonneg.bell {e : Finset P → ℝ} (he : StarNonneg e) {A B : P} (h : A ≠ B) :
    0 ≤ QG.val e (bell A B) := by
  have := he (fun p => if p = A ∨ p = B then 1 else 0) (fun p => by split_ifs <;> simp)
  unfold QG.val at *
  simpa only [bell_star h] using this

/-- `∑_J q_J y(J) = -(1/2) ∑_i e(b_ci) y_i` if `e(b_co) = e(b_oi) = 0`. -/
theorem sum_q_width (e : Finset P → ℝ) {c o : P} (hco : c ≠ o) (h1 : QG.val e (bell c o) = 0)
    (h2 : ∀ i ∈ rest c o, QG.val e (bell o i) = 0) (y : P → ℝ) :
    ∑ J ∈ (rest c o).powerset, coef e (insert c J) * ∑ i ∈ J, y i
      = -(1 / 2) * ∑ i ∈ rest c o, QG.val e (bell c i) * y i := by
  rw [sum_width, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have a := count_o hco e hi
  have b := count_c hco e hi
  rw [h2 i hi] at a
  rw [h1] at b
  rw [← b]
  linear_combination (y i / 2) * a

/-- The common part of (i) and (ii): only the stars `Σ` are used. -/
theorem test_of_legs (e : Finset P → ℝ) {c o : P} (hco : c ≠ o) (h1 : QG.val e (bell c o) = 0)
    (h2 : ∀ i ∈ rest c o, QG.val e (bell o i) = 0) (y : P → ℝ) (hy : ∀ i ∈ rest c o, 0 ≤ y i)
    (hS : ∀ s (hs : 0 ≤ s) (hs' : s ≤ ∑ i ∈ rest c o, y i),
      0 ≤ QG.val e (starGraph (legs c o y s) (legs_nonneg hy hs hs')))
    (h : ℝ → ℝ) (hc : ConcaveOn ℝ (Set.Icc 0 (∑ i ∈ rest c o, y i)) h)
    (h3 : ∑ i ∈ rest c o, QG.val e (bell c i) * y i = 0 ∨
      (0 ≤ ∑ i ∈ rest c o, QG.val e (bell c i) * y i ∧
        AntitoneOn h (Set.Icc 0 (∑ i ∈ rest c o, y i)))) :
    0 ≤ ∑ J ∈ (rest c o).powerset, coef e (insert c J) * h (∑ i ∈ J, y i) := by
  refine concave_test (rest c o).powerset (fun J => coef e (insert c J)) (fun J => ∑ i ∈ J, y i)
    (∑ i ∈ rest c o, y i) (fun J hJ => ?_) ?_ (fun s hs => ?_) h hc ?_
  · have hJ := mem_powerset.1 hJ
    exact ⟨sum_nonneg fun i hi => hy i (hJ hi),
      sum_le_sum_of_subset_of_nonneg hJ fun i hi _ => hy i hi⟩
  · rw [sum_q hco, h1]
  · have := hS s hs.1 hs.2
    have z : ∑ i ∈ rest c o, QG.val e (bell o i) * y i = 0 :=
      sum_eq_zero fun i hi => by rw [h2 i hi, zero_mul]
    rw [lemma_star e hco y hy s hs.1 hs.2, h1, z] at this
    simp only [zero_mul] at this
    linarith
  · rw [sum_q_width e hco h1 h2 y]
    rcases h3 with h3 | ⟨h3, h4⟩
    · left; rw [h3]; ring
    · right; exact ⟨by linarith, h4⟩

/-- **Theorem "startest" (i), first half.** If `e ≥ 0` on all star graphs and
`e(b_co) = e(b_oi) = 0` for all `i ∈ M`, then the test holds for all nonincreasing concave `h`. -/
theorem startest_nonincreasing (e : Finset P → ℝ) (he : StarNonneg e) {c o : P} (hco : c ≠ o)
    (h1 : QG.val e (bell c o) = 0) (h2 : ∀ i ∈ rest c o, QG.val e (bell o i) = 0)
    (y : P → ℝ) (hy : ∀ i ∈ rest c o, 0 ≤ y i) (h : ℝ → ℝ)
    (hc : ConcaveOn ℝ (Set.Icc 0 (∑ i ∈ rest c o, y i)) h)
    (ha : AntitoneOn h (Set.Icc 0 (∑ i ∈ rest c o, y i))) :
    0 ≤ ∑ J ∈ (rest c o).powerset, coef e (insert c J) * h (∑ i ∈ J, y i) :=
  test_of_legs e hco h1 h2 y hy (fun _ _ _ => he _ _) h hc
    (.inr ⟨sum_nonneg fun i hi => mul_nonneg (he.bell (mem_rest.1 hi).2.symm) (hy i hi), ha⟩)

/-- **Theorem "startest" (i), second half.** If in addition `e(b_ci) = 0` for all `i ∈ M`, then
`e` passes the test for `(c,o)`. -/
theorem startest_i (e : Finset P → ℝ) (he : StarNonneg e) {c o : P} (hco : c ≠ o)
    (h1 : QG.val e (bell c o) = 0) (h2 : ∀ i ∈ rest c o, QG.val e (bell o i) = 0)
    (h3 : ∀ i ∈ rest c o, QG.val e (bell c i) = 0) : PassesTest e c o := fun y hy h hc =>
  test_of_legs e hco h1 h2 y hy (fun _ _ _ => he _ _) h hc
    (.inl (sum_eq_zero fun i hi => by rw [h3 i hi, zero_mul]))

/-- A valid inequality passes the test at a pair where all these Bell coefficients vanish. -/
theorem valid_passes (e : Finset P → ℝ) (he : Valid e) {c o : P} (hco : c ≠ o)
    (h1 : QG.val e (bell c o) = 0) (h2 : ∀ i ∈ rest c o, QG.val e (bell o i) = 0)
    (h3 : ∀ i ∈ rest c o, QG.val e (bell c i) = 0) : PassesTest e c o :=
  startest_i e (Valid.starNonneg he) hco h1 h2 h3

/-- What passing the test forces on the Bell coefficients. -/
theorem passes_bell (e : Finset P → ℝ) {c o : P} (hco : c ≠ o) (ht : PassesTest e c o) :
    QG.val e (bell c o) = 0 ∧ ∀ i ∈ rest c o, QG.val e (bell c i) = QG.val e (bell o i) := by
  have q0 : QG.val e (bell c o) = 0 := by
    have a := ht (fun _ => 0) (fun _ _ => le_rfl) (fun _ => 1) (concaveOn_const _ (convex_Icc _ _))
    have b := ht (fun _ => 0) (fun _ _ => le_rfl) (fun _ => -1) (concaveOn_const _ (convex_Icc _ _))
    simp only [mul_one, mul_neg, sum_neg_distrib, sum_q hco] at a b
    linarith
  refine ⟨q0, fun i hi => ?_⟩
  have w : ∀ f : ℝ, ∑ J ∈ (rest c o).powerset, coef e (insert c J)
      * (f * ∑ j ∈ J, (if j = i then (1 : ℝ) else 0))
      = f * ∑ J ∈ (rest c o).powerset with i ∈ J, coef e (insert c J) := fun f => by
    rw [sum_filter, mul_sum]
    refine sum_congr rfl fun J _ => ?_
    rw [sum_ite_eq']
    split_ifs <;> ring
  have y0 : ∀ j ∈ rest c o, (0 : ℝ) ≤ (if j = i then (1 : ℝ) else 0) := fun j _ => by
    split_ifs <;> simp
  have lin : ∀ (f : ℝ) (D : Set ℝ), Convex ℝ D → ConcaveOn ℝ D (fun x => f * x) := fun f D hD =>
    ⟨hD, fun x _ y _ a b _ _ _ => by simp only [smul_eq_mul]; linarith⟩
  have a := ht _ y0 (fun x => 1 * x) (lin 1 _ (convex_Icc _ _))
  have b := ht _ y0 (fun x => -1 * x) (lin (-1) _ (convex_Icc _ _))
  rw [w] at a b
  have h1 := count_o hco e hi
  have h2 := count_c hco e hi
  linarith

theorem concave_kink (D : Set ℝ) (hD : Convex ℝ D) (s : ℝ) :
    ConcaveOn ℝ D (fun t => -max (t - s) 0) := by
  refine ⟨hD, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (le_max_left (x - s) 0) ha
  have h2 := mul_le_mul_of_nonneg_left (le_max_left (y - s) 0) hb
  have h3 := mul_nonneg ha (le_max_right (x - s) 0)
  have h4 := mul_nonneg hb (le_max_right (y - s) 0)
  have k : a * x + b * y - s = a * (x - s) + b * (y - s) := by linear_combination s * hab
  have : max (a * x + b * y - s) 0 ≤ a * max (x - s) 0 + b * max (y - s) 0 :=
    max_le (by linarith) (by linarith)
  linarith

/-- **Theorem "startest" (ii).** A superbalanced `e` passes the test for all pairs of parties if and
only if `e ≥ 0` on every star graph in which two legs together have half of the total weight. -/
theorem startest_ii (e : Finset P → ℝ) (he : Superbalanced e) :
    (∀ c o : P, c ≠ o → PassesTest e c o) ↔
      ∀ (l : P → ℝ) (hl : ∀ p, 0 ≤ l p),
        (∃ c o : P, c ≠ o ∧ l c + l o = (∑ p, l p) / 2) → 0 ≤ QG.val e (starGraph l hl) := by
  constructor
  · rintro H l hl ⟨c, o, hco, hh⟩
    have t := sum_all hco l
    have hs' : l o ≤ ∑ i ∈ rest c o, l i := by linarith [hl c]
    have hlegs : legs c o l (l o) = l := by
      funext p
      unfold legs
      split_ifs with h1 h2
      · subst h1; linarith
      · rw [h2]
      · rfl
    have L := lemma_star e hco l (fun i _ => hl i) (l o) (hl o) hs'
    have T := H c o hco l (fun i _ => hl i) (fun t => -max (t - l o) 0)
      (concave_kink _ (convex_Icc _ _) _)
    simp only [mul_neg, sum_neg_distrib] at T
    have z : ∑ i ∈ rest c o, QG.val e (bell o i) * l i = 0 :=
      sum_eq_zero fun i hi => by rw [he o i (mem_rest.1 hi).1.symm, zero_mul]
    rw [he c o hco, z] at L
    simp only [hlegs, zero_mul] at L
    linarith
  · intro H c o hco y hy h hc
    refine test_of_legs e hco (he c o hco) (fun i hi => he o i (mem_rest.1 hi).1.symm) y hy
      (fun s hs hs' => H _ _ ⟨c, o, hco, ?_⟩) h hc
      (.inl (sum_eq_zero fun i hi => by rw [he c i (mem_rest.1 hi).2.symm, zero_mul]))
    rw [legs_total hco]
    simp only [legs, if_true, if_neg hco.symm]; ring
end
end QGStar

#print axioms QGStar.concave_test
#print axioms QGStar.startest_nonincreasing
#print axioms QGStar.startest_i
#print axioms QGStar.valid_passes
#print axioms QGStar.passes_bell
#print axioms QGStar.startest_ii
