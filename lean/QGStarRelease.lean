import QGStarTest

/-! # Splitting Bell pairs off a star graph (Lemma "release") and Theorem "nonsb"

Sums over pairs of parties are written over `univ.offDiag`, the ordered pairs `(i,j)`, `i ≠ j`.
Every unordered pair occurs twice, so the factor `1/2` of the paper becomes `1/4`. -/

namespace QGStar
open Finset QG

section
variable {P : Type} [Fintype P] [DecidableEq P]

theorem pair_sum {k m : P} (h : k ≠ m) (g : P × P → ℝ) :
    ∑ p ∈ (univ : Finset P).offDiag, (if (p.1 = k ∧ p.2 = m) ∨ (p.1 = m ∧ p.2 = k) then g p else 0)
      = g (k, m) + g (m, k) := by
  have a : ∀ p : P × P, (if (p.1 = k ∧ p.2 = m) ∨ (p.1 = m ∧ p.2 = k) then g p else 0)
      = (if p = (k, m) then g p else 0) + (if p = (m, k) then g p else 0) := by
    rintro ⟨x, y⟩
    simp only [Prod.mk.injEq]
    by_cases h1 : x = k ∧ y = m
    · obtain ⟨rfl, rfl⟩ := h1; simp [h]
    · by_cases h2 : x = m ∧ y = k
      · obtain ⟨rfl, rfl⟩ := h2; simp [h.symm]
      · simp [h1, h2]
  simp only [a, sum_add_distrib, sum_ite_eq', mem_offDiag, mem_univ, true_and, ne_eq, h, h.symm,
    not_false_eq_true, if_true]

/-- `(l_i + l_j - W/2)₊`, half of the mutual information of `i`, `j` in the star. -/
noncomputable def exc (l : P → ℝ) (i j : P) : ℝ := max (l i + l j - (∑ p, l p) / 2) 0

theorem exc_nonneg (l : P → ℝ) (i j : P) : 0 ≤ exc l i j := le_max_right _ _

theorem star_I' (l : P → ℝ) (hl : ∀ p, 0 ≤ l p) (hh : ∀ p, l p ≤ (∑ p, l p) / 2) {i j : P}
    (h : i ≠ j) : (starGraph l hl).I i j = 2 * exc l i j := by
  unfold Network.I exc
  rw [star_S, star_S, star_S]
  simp only [sum_compl, sum_singleton, sum_pair h]
  rw [min_eq_left (by linarith [hh i]), min_eq_left (by linarith [hh j])]
  rcases le_total (l i + l j) ((∑ p, l p) / 2) with k | k
  · rw [min_eq_left (by linarith), max_eq_right (by linarith)]; ring
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]; ring

/-- A leg above half of the total weight can be lowered without changing an entropy. -/
theorem normalise (l : P → ℝ) (hl : ∀ p, 0 ≤ l p) : ∃ l₁ : P → ℝ, (∀ p, 0 ≤ l₁ p) ∧
    (∀ p, l₁ p ≤ (∑ p, l₁ p) / 2) ∧ ∀ X : Finset P,
      min (∑ p ∈ X, l p) (∑ p ∈ Xᶜ, l p) = min (∑ p ∈ X, l₁ p) (∑ p ∈ Xᶜ, l₁ p) := by
  by_cases H : ∀ p, l p ≤ (∑ p, l p) / 2
  · exact ⟨l, hl, H, fun _ => rfl⟩
  push Not at H
  obtain ⟨j, hj⟩ := H
  obtain ⟨W, hW⟩ : ∃ W, W = ∑ p, l p := ⟨_, rfl⟩
  rw [← hW] at hj
  have one : ∀ Z : Finset P, j ∈ Z → l j ≤ ∑ p ∈ Z, l p := fun Z hZ =>
    single_le_sum (f := l) (fun p _ => hl p) hZ
  have oneW : l j ≤ W := by rw [hW]; exact one univ (mem_univ _)
  have two : ∀ p, p ≠ j → l p + l j ≤ W := fun p hp => by
    have := sum_le_univ_sum_of_nonneg (s := {p, j}) hl
    rw [sum_pair hp, ← hW] at this
    exact this
  have cX : ∀ X : Finset P, ∑ p ∈ Xᶜ, l p = W - ∑ p ∈ X, l p := fun X => by
    rw [hW]; exact sum_compl l X
  obtain ⟨l₁, hl₁⟩ : ∃ l₁ : P → ℝ, ∀ p, l₁ p = l p + if p = j then W - 2 * l j else 0 :=
    ⟨_, fun _ => rfl⟩
  have sX : ∀ Z : Finset P, ∑ p ∈ Z, l₁ p
      = ∑ p ∈ Z, l p + if j ∈ Z then W - 2 * l j else 0 := fun Z => by
    simp only [hl₁, sum_add_distrib, sum_ite_eq']
  have sW : ∑ p, l₁ p = 2 * (W - l j) := by
    rw [sX, ← hW, if_pos (mem_univ _)]; ring
  have v1 : l₁ j = W - l j := by rw [hl₁, if_pos rfl]; ring
  have v2 : ∀ p, p ≠ j → l₁ p = l p := fun p h => by rw [hl₁, if_neg h, add_zero]
  refine ⟨l₁, fun p => ?_, fun p => ?_, fun X => ?_⟩
  · by_cases h : p = j
    · rw [h, v1]; linarith
    · rw [v2 p h]; exact hl p
  · rw [sW]
    by_cases h : p = j
    · rw [h, v1]; linarith
    · rw [v2 p h]; linarith [two p h]
  · rw [sX, sX, cX]
    by_cases h : j ∈ X
    · have h' : j ∉ Xᶜ := fun x => (mem_compl.1 x) h
      have := one X h
      rw [if_pos h, if_neg h']
      simp only [min_def]
      split_ifs <;> linarith
    · have h' : j ∈ Xᶜ := mem_compl.2 h
      have := one Xᶜ h'
      rw [cX] at this
      rw [if_neg h, if_pos h']
      simp only [min_def]
      split_ifs <;> linarith

/-- One step: a Bell pair of weight `γ = l_i + l_j - W/2 > 0` is split off. -/
theorem release_step (l : P → ℝ) (hl : ∀ p, 0 ≤ l p) (hh : ∀ p, l p ≤ (∑ p, l p) / 2) {i j : P}
    (hij : i ≠ j) (hg : 0 < l i + l j - (∑ p, l p) / 2) : ∃ l₁ : P → ℝ, (∀ p, 0 ≤ l₁ p) ∧
    (∀ p, l₁ p ≤ (∑ p, l₁ p) / 2) ∧
    (∀ k m, k ≠ m → exc l k m = exc l₁ k m
      + if (k = i ∧ m = j) ∨ (k = j ∧ m = i) then exc l i j else 0) ∧
    ∀ X : Finset P, min (∑ p ∈ X, l p) (∑ p ∈ Xᶜ, l p)
      = exc l i j * (if (i ∈ X ↔ j ∈ X) then 0 else 1)
        + min (∑ p ∈ X, l₁ p) (∑ p ∈ Xᶜ, l₁ p) := by
  obtain ⟨W, hW⟩ : ∃ W, W = ∑ p, l p := ⟨_, rfl⟩
  rw [← hW] at hh hg
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = l i + l j - W / 2 := ⟨_, rfl⟩
  rw [← hγ] at hg
  have hE : exc l i j = γ := by
    unfold exc; rw [← hW, ← hγ]; exact max_eq_left hg.le
  have two : ∀ Z : Finset P, i ∈ Z → j ∈ Z → l i + l j ≤ ∑ p ∈ Z, l p := fun Z a b => by
    have s : ({i, j} : Finset P) ⊆ Z := insert_subset a (singleton_subset_iff.2 b)
    have := sum_le_sum_of_subset_of_nonneg s fun p _ _ => hl p
    rwa [sum_pair hij] at this
  have three : ∀ p, p ≠ i → p ≠ j → l p + (l i + l j) ≤ W := fun p a b => by
    have n : p ∉ ({i, j} : Finset P) := by simp [a, b]
    have := sum_le_univ_sum_of_nonneg (s := insert p {i, j}) hl
    rwa [sum_insert n, sum_pair hij, ← hW] at this
  have four : ∀ k m, k ≠ m → k ≠ i → k ≠ j → m ≠ i → m ≠ j →
      l k + (l m + (l i + l j)) ≤ W := fun k m a b c d f => by
    have n1 : m ∉ ({i, j} : Finset P) := by simp [d, f]
    have n2 : k ∉ (insert m {i, j} : Finset P) := by simp [a, b, c]
    have := sum_le_univ_sum_of_nonneg (s := insert k (insert m {i, j})) hl
    rwa [sum_insert n2, sum_insert n1, sum_pair hij, ← hW] at this
  have cX : ∀ X : Finset P, ∑ p ∈ Xᶜ, l p = W - ∑ p ∈ X, l p := fun X => by
    rw [hW]; exact sum_compl l X
  obtain ⟨l₁, hl₁⟩ : ∃ l₁ : P → ℝ, ∀ p, l₁ p =
    l p - (if p = i then γ else 0) - (if p = j then γ else 0) := ⟨_, fun _ => rfl⟩
  have sX : ∀ Z : Finset P, ∑ p ∈ Z, l₁ p
      = ∑ p ∈ Z, l p - (if i ∈ Z then γ else 0) - (if j ∈ Z then γ else 0) := fun Z => by
    simp only [hl₁, sum_sub_distrib, sum_ite_eq']
  have sW : ∑ p, l₁ p = W - 2 * γ := by
    rw [sX, ← hW, if_pos (mem_univ _), if_pos (mem_univ _)]; ring
  have v1 : l₁ i = l i - γ := by rw [hl₁, if_pos rfl, if_neg hij, sub_zero]
  have v2 : l₁ j = l j - γ := by rw [hl₁, if_neg hij.symm, if_pos rfl, sub_zero]
  have v3 : ∀ p, p ≠ i → p ≠ j → l₁ p = l p := fun p a b => by
    rw [hl₁, if_neg a, if_neg b, sub_zero, sub_zero]
  rw [hE]
  refine ⟨l₁, fun p => ?_, fun p => ?_, fun k m hkm => ?_, fun X => ?_⟩
  · by_cases a : p = i
    · rw [a, v1]; linarith [hh j]
    · by_cases b : p = j
      · rw [b, v2]; linarith [hh i]
      · rw [v3 p a b]; exact hl p
  · rw [sW]
    by_cases a : p = i
    · rw [a, v1]; linarith [hh i]
    · by_cases b : p = j
      · rw [b, v2]; linarith [hh j]
      · rw [v3 p a b]; linarith [three p a b]
  · unfold exc
    rw [sW, ← hW]
    by_cases a : k = i
    · by_cases b : m = j
      · have t : (k = i ∧ m = j) ∨ (k = j ∧ m = i) := .inl ⟨a, b⟩
        rw [if_pos t, a, b, v1, v2]
        simp only [max_def]
        split_ifs <;> linarith
      · have c : m ≠ i := fun x => hkm (a.trans x.symm)
        have t : ¬((k = i ∧ m = j) ∨ (k = j ∧ m = i)) := by
          rintro (⟨_, x⟩ | ⟨_, x⟩)
          exacts [b x, c x]
        rw [if_neg t, a, v1, v3 m c b, add_zero]
        congr 1; ring
    · by_cases b : k = j
      · by_cases c : m = i
        · have t : (k = i ∧ m = j) ∨ (k = j ∧ m = i) := .inr ⟨b, c⟩
          rw [if_pos t, b, c, v1, v2]
          simp only [max_def]
          split_ifs <;> linarith
        · have d : m ≠ j := fun x => hkm (b.trans x.symm)
          have t : ¬((k = i ∧ m = j) ∨ (k = j ∧ m = i)) := by
            rintro (⟨x, _⟩ | ⟨_, x⟩)
            exacts [a x, c x]
          rw [if_neg t, b, v2, v3 m c d, add_zero]
          congr 1; ring
      · have t : ¬((k = i ∧ m = j) ∨ (k = j ∧ m = i)) := by
          rintro (⟨x, _⟩ | ⟨x, _⟩)
          exacts [a x, b x]
        rw [if_neg t, v3 k a b, add_zero]
        by_cases c : m = i
        · rw [c, v1]; congr 1; ring
        · by_cases d : m = j
          · rw [d, v2]; congr 1; ring
          · have := four k m hkm a b c d
            rw [v3 m c d]
            simp only [max_def]
            split_ifs <;> linarith
  · rw [sX, sX, cX]
    simp only [mem_compl]
    by_cases a : i ∈ X <;> by_cases b : j ∈ X
    · have := two X a b
      simp only [a, b, if_true, not_true_eq_false, if_false, mul_zero, min_def]
      split_ifs <;> linarith
    · simp only [a, b, if_true, not_true_eq_false, not_false_eq_true, if_false, iff_false,
        mul_one, min_def]
      split_ifs <;> linarith
    · simp only [a, b, if_true, not_true_eq_false, not_false_eq_true, if_false, iff_true,
        mul_one, min_def]
      split_ifs <;> linarith
    · have := two Xᶜ (mem_compl.2 a) (mem_compl.2 b)
      rw [cX] at this
      simp only [a, b, if_true, not_false_eq_true, if_false, mul_zero, min_def]
      split_ifs <;> linarith

/-- The steps for all pairs in `Q`. -/
theorem release_all (l : P → ℝ) (hl : ∀ p, 0 ≤ l p) (hh : ∀ p, l p ≤ (∑ p, l p) / 2)
    (Q : Finset (P × P)) : ∃ l₁ : P → ℝ, (∀ p, 0 ≤ l₁ p) ∧ (∀ p, l₁ p ≤ (∑ p, l₁ p) / 2) ∧
    (∀ p ∈ Q, p.1 ≠ p.2 → exc l₁ p.1 p.2 = 0) ∧
    ∀ X : Finset P, min (∑ p ∈ X, l p) (∑ p ∈ Xᶜ, l p)
      = ∑ p ∈ (univ : Finset P).offDiag, (exc l p.1 p.2 - exc l₁ p.1 p.2) / 2
          * (if (p.1 ∈ X ↔ p.2 ∈ X) then 0 else 1)
        + min (∑ p ∈ X, l₁ p) (∑ p ∈ Xᶜ, l₁ p) := by
  induction Q using Finset.induction_on with
  | empty => exact ⟨l, hl, hh, by simp, fun X => by simp⟩
  | insert q Q _ ih =>
    obtain ⟨l', a, b, c, d⟩ := ih
    obtain ⟨i, j⟩ := q
    by_cases hij : i = j
    · refine ⟨l', a, b, fun p hp hp' => ?_, d⟩
      rcases mem_insert.1 hp with hp | hp
      · rw [hp] at hp'; exact absurd hij hp'
      · exact c p hp hp'
    by_cases hg : l' i + l' j - (∑ p, l' p) / 2 ≤ 0
    · refine ⟨l', a, b, fun p hp hp' => ?_, d⟩
      rcases mem_insert.1 hp with hp | hp
      · rw [hp]
        change exc l' i j = 0
        unfold exc
        exact max_eq_right hg
      · exact c p hp hp'
    obtain ⟨l₁, a1, b1, c1, d1⟩ := release_step l' a b hij (not_le.1 hg)
    refine ⟨l₁, a1, b1, fun p hp hp' => ?_, fun X => ?_⟩
    · rcases mem_insert.1 hp with hp | hp
      · have t : (i = i ∧ j = j) ∨ (i = j ∧ j = i) := .inl ⟨rfl, rfl⟩
        have k := c1 i j hij
        rw [if_pos t] at k
        rw [hp]
        change exc l₁ i j = 0
        linarith
      · have k := c1 p.1 p.2 hp'
        have k0 := exc_nonneg l₁ p.1 p.2
        have k1 := exc_nonneg l' i j
        rw [c p hp hp'] at k
        split_ifs at k <;> linarith
    · have s : ∑ p ∈ (univ : Finset P).offDiag, (exc l p.1 p.2 - exc l₁ p.1 p.2) / 2
          * (if (p.1 ∈ X ↔ p.2 ∈ X) then (0 : ℝ) else 1)
          = ∑ p ∈ (univ : Finset P).offDiag, (exc l p.1 p.2 - exc l' p.1 p.2) / 2
              * (if (p.1 ∈ X ↔ p.2 ∈ X) then 0 else 1)
            + ∑ p ∈ (univ : Finset P).offDiag, (if (p.1 = i ∧ p.2 = j) ∨ (p.1 = j ∧ p.2 = i) then
              exc l' i j / 2 * (if (p.1 ∈ X ↔ p.2 ∈ X) then 0 else 1) else 0) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun p hp => ?_
        rw [c1 p.1 p.2 (mem_offDiag.1 hp).2.2]
        by_cases h1 : (p.1 = i ∧ p.2 = j) ∨ (p.1 = j ∧ p.2 = i)
        · rw [if_pos h1, if_pos h1]; ring
        · rw [if_neg h1, if_neg h1]; ring
      have s2 := pair_sum hij
        (fun p => exc l' i j / 2 * (if (p.1 ∈ X ↔ p.2 ∈ X) then (0 : ℝ) else 1))
      have s3 : (if (j ∈ X ↔ i ∈ X) then (0 : ℝ) else 1) = if (i ∈ X ↔ j ∈ X) then 0 else 1 :=
        if_congr iff_comm rfl rfl
      dsimp only at s2
      rw [s3] at s2
      rw [d X, d1 X, s, s2]
      ring

/-- **Lemma "release".** Every star graph has the entropies of Bell pairs of weights `I(i:j)/2`
together with a star graph in which all mutual informations of two parties vanish. -/
theorem release (l : P → ℝ) (hl : ∀ p, 0 ≤ l p) : ∃ (l₀ : P → ℝ) (h₀ : ∀ p, 0 ≤ l₀ p),
    (∀ i j, i ≠ j → (starGraph l₀ h₀).I i j = 0) ∧
    ∀ X, (starGraph l hl).S X = ∑ p ∈ (univ : Finset P).offDiag,
      (starGraph l hl).I p.1 p.2 / 4 * (bell p.1 p.2).S X + (starGraph l₀ h₀).S X := by
  obtain ⟨l₁, a, b, c⟩ := normalise l hl
  obtain ⟨l₀, a0, b0, c0, d0⟩ := release_all l₁ a b univ
  have SS : ∀ X, (starGraph l hl).S X = (starGraph l₁ a).S X := fun X => by
    rw [star_S, star_S, c X]
  refine ⟨l₀, a0, fun i j hij => ?_, fun X => ?_⟩
  · have z : exc l₀ i j = 0 := c0 (i, j) (mem_univ _) hij
    rw [star_I' l₀ a0 b0 hij, z, mul_zero]
  · rw [SS, star_S, star_S, d0 X]
    congr 1
    refine sum_congr rfl fun p hp => ?_
    have hp := (mem_offDiag.1 hp).2.2
    have II : (starGraph l hl).I p.1 p.2 = (starGraph l₁ a).I p.1 p.2 := by
      simp only [Network.I, SS]
    rw [II, star_I' l₁ a b hp, c0 p (mem_univ _) hp, bell_S hp]
    ring

/-! ## Theorem "nonsb" -/

/-- The functional `i_ij(S) = S(i) + S(j) - S(ij)`. -/
def iPair (i j : P) : Finset P → ℝ := fun X =>
  (if X = {i} then 1 else 0) + (if X = {j} then 1 else 0) - (if X = {i, j} then 1 else 0)

theorem val_iPair (i j : P) (N : Network P) : QG.val (iPair i j) N = N.I i j := by
  simp only [QG.val, iPair, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, ite_mul, one_mul,
    zero_mul, sum_ite_eq', mem_univ, if_true, Network.I]

/-- `e₀ = e - ∑_{pairs} (1/2) e(b_ij) i_ij`. -/
noncomputable def balanced (e : Finset P → ℝ) : Finset P → ℝ := fun X =>
  e X - ∑ p ∈ (univ : Finset P).offDiag, QG.val e (bell p.1 p.2) / 4 * iPair p.1 p.2 X

theorem val_sub_sum (e : Finset P → ℝ) (s : Finset (P × P)) (a : P × P → ℝ)
    (f : P × P → Finset P → ℝ) (N : Network P) : QG.val (fun X => e X - ∑ p ∈ s, a p * f p X) N
      = QG.val e N - ∑ p ∈ s, a p * QG.val (f p) N := by
  unfold QG.val
  simp only [sub_mul, sum_sub_distrib, sum_mul, mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun p _ => sum_congr rfl fun X _ => by ring

theorem val_balanced (e : Finset P → ℝ) (N : Network P) : QG.val (balanced e) N
    = QG.val e N
      - ∑ p ∈ (univ : Finset P).offDiag, QG.val e (bell p.1 p.2) / 4 * N.I p.1 p.2 := by
  refine (val_sub_sum e _ (fun p => QG.val e (bell p.1 p.2) / 4) (fun p => iPair p.1 p.2) N).trans ?_
  simp only [val_iPair]

theorem bell_I {i j k m : P} (hij : i ≠ j) (hkm : k ≠ m) : (bell k m).I i j
    = if (i = k ∧ j = m) ∨ (i = m ∧ j = k) then 2 else 0 := by
  unfold Network.I
  rw [bell_S hkm, bell_S hkm, bell_S hkm]
  simp only [mem_singleton, mem_insert]
  by_cases a : i = k
  · subst a
    by_cases d : j = m
    · subst d; simp [hij, hij.symm]; try norm_num
    · simp [hij, hkm, hkm.symm, d, Ne.symm d]
  · by_cases b : i = m
    · subst b
      by_cases c : j = k
      · subst c; simp [hij, hij.symm]; try norm_num
      · simp [hij, hkm, hkm.symm, c, Ne.symm c]
    · by_cases c : j = k
      · subst c; simp [hij, hij.symm, hkm, hkm.symm, b, Ne.symm b]
      · by_cases d : j = m
        · subst d; simp [hij, hij.symm, hkm, hkm.symm, a, Ne.symm a]
        · simp [a, b, c, d, Ne.symm a, Ne.symm b, Ne.symm c, Ne.symm d]

theorem val_bell_comm (e : Finset P → ℝ) {k m : P} (h : k ≠ m) :
    QG.val e (bell m k) = QG.val e (bell k m) := by
  unfold QG.val
  refine sum_congr rfl fun X _ => ?_
  rw [bell_S h, bell_S h.symm]
  congr 1
  exact if_congr iff_comm rfl rfl

theorem balanced_superbalanced (e : Finset P → ℝ) : Superbalanced (balanced e) := by
  intro k m h
  rw [val_balanced]
  have a : ∀ p ∈ (univ : Finset P).offDiag, QG.val e (bell p.1 p.2) / 4 * (bell k m).I p.1 p.2
      = if (p.1 = k ∧ p.2 = m) ∨ (p.1 = m ∧ p.2 = k) then QG.val e (bell p.1 p.2) / 2 else 0 :=
    fun p hp => by
      rw [bell_I (mem_offDiag.1 hp).2.2 h]
      split_ifs <;> ring
  rw [sum_congr rfl a, pair_sum h (fun p => QG.val e (bell p.1 p.2) / 2)]
  simp only [val_bell_comm e h]; ring

theorem balanced_starNonneg (e : Finset P → ℝ) (he : StarNonneg e) : StarNonneg (balanced e) := by
  intro l hl
  obtain ⟨l₀, h₀, -, hS⟩ := release l hl
  have k : QG.val e (starGraph l hl) = ∑ p ∈ (univ : Finset P).offDiag,
      QG.val e (bell p.1 p.2) / 4 * (starGraph l hl).I p.1 p.2 + QG.val e (starGraph l₀ h₀) := by
    have k1 : QG.val e (starGraph l hl) = ∑ X, e X * (∑ p ∈ (univ : Finset P).offDiag,
        (starGraph l hl).I p.1 p.2 / 4 * (bell p.1 p.2).S X + (starGraph l₀ h₀).S X) :=
      sum_congr rfl fun X _ => by rw [← hS X]
    rw [k1]
    simp only [mul_add, sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ rfl
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    unfold QG.val
    rw [sum_div, sum_mul]
    exact sum_congr rfl fun X _ => by ring
  rw [val_balanced, k]
  have := he l₀ h₀
  linarith

/-- **Theorem "nonsb".** Let `e ≥ 0` on all star graphs. Then `e₀ = e - ∑ (1/2) e(b_ij) i_ij` is
superbalanced, it is nonnegative on all star graphs, and it passes the test for every pair. -/
theorem nonsb (e : Finset P → ℝ) (he : StarNonneg e) : Superbalanced (balanced e) ∧
    StarNonneg (balanced e) ∧ ∀ c o : P, c ≠ o → PassesTest (balanced e) c o := by
  have s := balanced_superbalanced e
  have n := balanced_starNonneg e he
  exact ⟨s, n, fun c o h => startest_i _ n h (s c o h) (fun i hi => s o i (mem_rest.1 hi).1.symm)
    (fun i hi => s c i (mem_rest.1 hi).2.symm)⟩

/-- The case of a valid inequality. -/
theorem nonsb_valid (e : Finset P → ℝ) (he : Valid e) : Superbalanced (balanced e) ∧
    StarNonneg (balanced e) ∧ ∀ c o : P, c ≠ o → PassesTest (balanced e) c o :=
  nonsb e (Valid.starNonneg he)

/-- The condition on the Bell coefficients in "startest" (i) cannot be dropped: `I(c:o) ≥ 0` is
valid and does not pass the test for `(c,o)`. -/
theorem subadditivity_fails {c o : P} (h : c ≠ o) :
    Valid (iPair c o) ∧ ¬ PassesTest (iPair c o) c o := by
  refine ⟨fun N => by rw [val_iPair]; exact N.I_nonneg c o, fun ht => ?_⟩
  have := (passes_bell _ h ht).1
  rw [val_iPair, bell_I h h] at this
  simp at this
end
end QGStar

#print axioms QGStar.release
#print axioms QGStar.val_balanced
#print axioms QGStar.nonsb
#print axioms QGStar.nonsb_valid
#print axioms QGStar.subadditivity_fails
