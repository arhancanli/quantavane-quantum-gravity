import QGThmA

/-! # Star graphs, the coefficients at a pair of parties, and Lemma "star"

Section 9 of the paper. `c`, `o` are two different parties, `rest c o` is the set `M` of the others.
For a functional `e` the coefficient of the region `X` is `coef e X = e X + e Xᶜ`, because a region
and its complement count as the same region; so `q_J = coef e (cJ)` and `p_J = coef e J`. -/

namespace QGStar
open Finset QG

section
variable {P : Type} [Fintype P] [DecidableEq P]

/-- Weights of a star: the inner vertex is `none`, the party `p` is `some p`, its leg is `l p`. -/
def legW (l : P → ℝ) : Option P → Option P → ℝ
  | none, some p => l p
  | some p, none => l p
  | _, _ => 0

/-- **The star graph** with one inner vertex and a leg of weight `l p ≥ 0` to every party `p`. -/
def starGraph (l : P → ℝ) (hl : ∀ p, 0 ≤ l p) : Network P where
  V := Option P
  w := legW l
  w_symm u v := by cases u <;> cases v <;> rfl
  w_nonneg u v := by cases u <;> cases v <;> simp [legW, hl]
  term := some
  term_inj := Option.some_injective P

theorem sum_mem (f : P → ℝ) (X : Finset P) : ∑ p ∈ X, f p = ∑ p, if p ∈ X then f p else 0 := by
  simp

theorem sum_compl (f : P → ℝ) (X : Finset P) : ∑ p ∈ Xᶜ, f p = ∑ p, f p - ∑ p ∈ X, f p := by
  rw [← Finset.sum_add_sum_compl X f]; ring

theorem cut_legW (l : P → ℝ) (X : Finset P) (U : Finset (Option P))
    (hU : ∀ p, some p ∈ U ↔ p ∈ X) :
    cut (legW l) U = if none ∈ U then ∑ p ∈ Xᶜ, l p else ∑ p ∈ X, l p := by
  rw [cut_if, sum_mem l X, sum_mem l Xᶜ]
  simp only [Fintype.sum_option, hU, legW]
  by_cases h : none ∈ U <;> simp [h]

/-- The entropy of `X` in a star: the inner vertex lies on one side or on the other. -/
theorem star_S (l : P → ℝ) (hl : ∀ p, 0 ≤ l p) (X : Finset P) :
    (starGraph l hl).S X = min (∑ p ∈ X, l p) (∑ p ∈ Xᶜ, l p) := by
  apply le_antisymm
  · refine le_min ?_ ?_
    · have h : ∀ p, some p ∈ X.map Function.Embedding.some ↔ p ∈ X := fun p => by simp
      have n : (none : Option P) ∉ X.map Function.Embedding.some := by simp
      have e := cut_legW l X (X.map Function.Embedding.some) h
      rw [if_neg n] at e
      exact ((starGraph l hl).S_le (X := X) (U := X.map Function.Embedding.some) h).trans_eq e
    · have h : ∀ p, some p ∈ insert none (X.map Function.Embedding.some) ↔ p ∈ X :=
        fun p => by simp
      have n : (none : Option P) ∈ insert none (X.map Function.Embedding.some) := by simp
      have e := cut_legW l X (insert none (X.map Function.Embedding.some)) h
      rw [if_pos n] at e
      exact ((starGraph l hl).S_le (X := X) (U := (insert none (X.map Function.Embedding.some) :
        Finset (Option P))) h).trans_eq e
  · refine (starGraph l hl).le_S fun U hU => ?_
    refine le_trans ?_ (cut_legW l X U hU).ge
    split_ifs
    exacts [min_le_right _ _, min_le_left _ _]

/-! ## The regions at a pair of parties -/

/-- The set `M` of the parties other than `c` and `o`. -/
def rest (c o : P) : Finset P := (univ.erase c).erase o

/-- The coefficient of the region `X`, which is also the region `Xᶜ`. -/
def coef (e : Finset P → ℝ) (X : Finset P) : ℝ := e X + e Xᶜ

theorem mem_rest {c o p : P} : p ∈ rest c o ↔ p ≠ o ∧ p ≠ c := by simp [rest]

theorem insert_rest (c o : P) : insert c (insert o (rest c o)) = univ := by
  ext p
  simp only [mem_insert, mem_rest, mem_univ, iff_true]
  tauto

theorem sum_all {c o : P} (h : c ≠ o) (f : P → ℝ) : ∑ p, f p = f c + f o + ∑ i ∈ rest c o, f i := by
  rw [← insert_rest c o, sum_insert (by simp [mem_rest, h]), sum_insert (by simp [mem_rest])]
  ring

theorem sum_flip (M : Finset P) (g : Finset P → ℝ) :
    ∑ J ∈ M.powerset, g (M \ J) = ∑ J ∈ M.powerset, g J := by
  refine Finset.sum_nbij' (fun J => M \ J) (fun J => M \ J) (fun J _ => ?_) (fun J _ => ?_)
    (fun J hJ => ?_) (fun J hJ => ?_) (fun _ _ => rfl)
  · exact mem_powerset.2 sdiff_subset
  · exact mem_powerset.2 sdiff_subset
  · exact Finset.sdiff_sdiff_eq_self (mem_powerset.1 hJ)
  · exact Finset.sdiff_sdiff_eq_self (mem_powerset.1 hJ)

/-- Collecting equal regions: every region is `cJ` or `J` with `J ⊆ M`, up to complement. -/
theorem sum_regions {c o : P} (h : c ≠ o) (e f : Finset P → ℝ) (hf : ∀ X, f Xᶜ = f X) :
    ∑ X, e X * f X = ∑ J ∈ (rest c o).powerset, coef e (insert c J) * f (insert c J)
      + ∑ J ∈ (rest c o).powerset, coef e J * f J := by
  have hc : c ∉ insert o (rest c o) := by simp [mem_rest, h]
  have ho : o ∉ rest c o := by simp [mem_rest]
  have e1 : ∑ J ∈ (rest c o).powerset, e (insert c J)ᶜ * f (insert c J)
      = ∑ J ∈ (rest c o).powerset, e (insert o J) * f (insert o J) := by
    rw [← sum_flip _ (fun J => e (insert o J) * f (insert o J))]
    refine sum_congr rfl fun J hJ => ?_
    have k : (insert c J)ᶜ = insert o (rest c o \ J) := by
      ext p
      have hp : p ∈ J → p ∈ rest c o := fun x => mem_powerset.1 hJ x
      simp only [mem_rest] at hp
      simp only [mem_compl, mem_insert, mem_sdiff, mem_rest]
      by_cases p1 : p = o
      · subst p1; simp only [ne_eq, not_true_eq_false, false_and, imp_false] at hp
        simp [hp, h.symm]
      · by_cases p2 : p = c <;> simp_all
    rw [← hf (insert c J), k]
  have e2 : ∑ J ∈ (rest c o).powerset, e Jᶜ * f J
      = ∑ J ∈ (rest c o).powerset, e (insert c (insert o J)) * f (insert c (insert o J)) := by
    rw [← sum_flip _ (fun J => e (insert c (insert o J)) * f (insert c (insert o J)))]
    refine sum_congr rfl fun J hJ => ?_
    have k : Jᶜ = insert c (insert o (rest c o \ J)) := by
      ext p
      have hp : p ∈ J → p ∈ rest c o := fun x => mem_powerset.1 hJ x
      simp only [mem_rest] at hp
      simp only [mem_compl, mem_insert, mem_sdiff, mem_rest]
      tauto
    rw [← hf J, k]
  have e0 : ∑ X, e X * f X = ∑ X ∈ (insert c (insert o (rest c o))).powerset, e X * f X := by
    rw [insert_rest, powerset_univ]
  rw [e0, sum_powerset_insert hc, sum_powerset_insert ho, sum_powerset_insert ho]
  simp only [coef, add_mul, sum_add_distrib]
  rw [e1, e2]; ring

/-- The value of `e` on a graph, with the coefficients `q_J` and `p_J`. -/
theorem val_regions {c o : P} (h : c ≠ o) (e : Finset P → ℝ) (N : Network P) :
    val e N = ∑ J ∈ (rest c o).powerset, coef e (insert c J) * N.S (insert c J)
      + ∑ J ∈ (rest c o).powerset, coef e J * N.S J :=
  sum_regions h e N.S N.S_compl

/-- First part of (counts): `∑_J q_J = e(b_co)`. -/
theorem sum_q {c o : P} (h : c ≠ o) (e : Finset P → ℝ) :
    ∑ J ∈ (rest c o).powerset, coef e (insert c J) = val e (bell c o) := by
  rw [val_regions h]
  have a : ∀ J ∈ (rest c o).powerset,
      coef e (insert c J) * (bell c o).S (insert c J) = coef e (insert c J) := fun J hJ => by
    have ho : o ∉ J := fun x => (mem_rest.1 (mem_powerset.1 hJ x)).1 rfl
    rw [bell_S h]; simp [h.symm, ho]
  have b : ∀ J ∈ (rest c o).powerset, coef e J * (bell c o).S J = 0 := fun J hJ => by
    have ho : o ∉ J := fun x => (mem_rest.1 (mem_powerset.1 hJ x)).1 rfl
    have hc : c ∉ J := fun x => (mem_rest.1 (mem_powerset.1 hJ x)).2 rfl
    rw [bell_S h]; simp [hc, ho]
  rw [sum_congr rfl a, sum_congr rfl b]; simp

/-- Second part of (counts): `r_i + m_i = e(b_oi)`. -/
theorem count_o {c o : P} (h : c ≠ o) (e : Finset P → ℝ) {i : P} (hi : i ∈ rest c o) :
    ∑ J ∈ (rest c o).powerset with i ∈ J, coef e (insert c J)
      + ∑ J ∈ (rest c o).powerset with i ∈ J, coef e J = val e (bell o i) := by
  obtain ⟨i1, i2⟩ := mem_rest.1 hi
  rw [val_regions h, sum_filter, sum_filter]
  congr 1 <;> refine sum_congr rfl fun J hJ => ?_
  · have ho : o ∉ J := fun x => (mem_rest.1 (mem_powerset.1 hJ x)).1 rfl
    rw [bell_S i1.symm]
    by_cases x : i ∈ J <;> simp [x, ho, h.symm, i2]
  · have ho : o ∉ J := fun x => (mem_rest.1 (mem_powerset.1 hJ x)).1 rfl
    rw [bell_S i1.symm]
    by_cases x : i ∈ J <;> simp [x, ho]

/-- Third part of (counts): `e(b_co) - r_i + m_i = e(b_ci)`. -/
theorem count_c {c o : P} (h : c ≠ o) (e : Finset P → ℝ) {i : P} (hi : i ∈ rest c o) :
    val e (bell c o) - ∑ J ∈ (rest c o).powerset with i ∈ J, coef e (insert c J)
      + ∑ J ∈ (rest c o).powerset with i ∈ J, coef e J = val e (bell c i) := by
  obtain ⟨i1, i2⟩ := mem_rest.1 hi
  rw [val_regions h e (bell c i), ← sum_q h, sum_filter, sum_filter, ← sum_sub_distrib]
  congr 1 <;> refine sum_congr rfl fun J hJ => ?_
  · rw [bell_S i2.symm]
    by_cases x : i ∈ J <;> simp [x, i2]
  · have hc : c ∉ J := fun x => (mem_rest.1 (mem_powerset.1 hJ x)).2 rfl
    rw [bell_S i2.symm]
    by_cases x : i ∈ J <;> simp [x, hc]

/-- `∑_J g_J y(J) = ∑_i (∑_{J ∋ i} g_J) y_i`. -/
theorem sum_width (M : Finset P) (g : Finset P → ℝ) (y : P → ℝ) :
    ∑ J ∈ M.powerset, g J * ∑ i ∈ J, y i
      = ∑ i ∈ M, (∑ J ∈ M.powerset with i ∈ J, g J) * y i := by
  have a : ∀ J ∈ M.powerset, g J * ∑ i ∈ J, y i = ∑ i ∈ M, if i ∈ J then g J * y i else 0 := by
    intro J hJ
    rw [mul_sum, ← sum_filter]
    congr 1
    ext i
    simp only [mem_filter]
    exact ⟨fun x => ⟨mem_powerset.1 hJ x, x⟩, fun x => x.2⟩
  rw [sum_congr rfl a, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul, sum_filter]

/-! ## Lemma "star" -/

/-- The legs of `Σ`: `Y - s` to `c`, `s` to `o` and `y_i` to `i ∈ M`, where `Y = ∑_{i ∈ M} y_i`. -/
def legs (c o : P) (y : P → ℝ) (s : ℝ) : P → ℝ := fun p =>
  if p = c then ∑ i ∈ rest c o, y i - s else if p = o then s else y p

theorem legs_nonneg {c o : P} {y : P → ℝ} (hy : ∀ i ∈ rest c o, 0 ≤ y i) {s : ℝ} (hs : 0 ≤ s)
    (hs' : s ≤ ∑ i ∈ rest c o, y i) (p : P) : 0 ≤ legs c o y s p := by
  unfold legs
  split_ifs with h1 h2
  · linarith
  · exact hs
  · exact hy p (mem_rest.2 ⟨h2, h1⟩)

theorem legs_rest {c o : P} (y : P → ℝ) (s : ℝ) {J : Finset P} (hJ : J ⊆ rest c o) :
    ∑ p ∈ J, legs c o y s p = ∑ i ∈ J, y i :=
  sum_congr rfl fun p hp => by
    obtain ⟨h1, h2⟩ := mem_rest.1 (hJ hp)
    simp [legs, h1, h2]

theorem legs_total {c o : P} (h : c ≠ o) (y : P → ℝ) (s : ℝ) :
    ∑ p, legs c o y s p = 2 * ∑ i ∈ rest c o, y i := by
  rw [sum_all h, legs_rest y s Subset.rfl]
  simp only [legs, if_true, if_neg h.symm]; ring

/-- **Lemma "star"**: the value of any functional `e` on the star `Σ`. -/
theorem lemma_star (e : Finset P → ℝ) {c o : P} (h : c ≠ o) (y : P → ℝ)
    (hy : ∀ i ∈ rest c o, 0 ≤ y i) (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ ∑ i ∈ rest c o, y i) :
    val e (starGraph (legs c o y s) (legs_nonneg hy hs hs'))
      = val e (bell c o) * (∑ i ∈ rest c o, y i - s) + ∑ i ∈ rest c o, val e (bell o i) * y i
        - 2 * ∑ J ∈ (rest c o).powerset, coef e (insert c J) * max (∑ i ∈ J, y i - s) 0 := by
  rw [val_regions h e (starGraph _ _)]
  have a : ∀ J ∈ (rest c o).powerset, coef e (insert c J)
      * (starGraph (legs c o y s) (legs_nonneg hy hs hs')).S (insert c J)
      = coef e (insert c J) * (∑ i ∈ rest c o, y i - s) + coef e (insert c J) * ∑ i ∈ J, y i
        - 2 * (coef e (insert c J) * max (∑ i ∈ J, y i - s) 0) := fun J hJ => by
    have hc : c ∉ J := fun x => (mem_rest.1 (mem_powerset.1 hJ x)).2 rfl
    rw [star_S, sum_compl, legs_total h, sum_insert hc, legs_rest y s (mem_powerset.1 hJ)]
    have : legs c o y s c = ∑ i ∈ rest c o, y i - s := by simp [legs]
    rw [this]
    rcases le_total (∑ i ∈ J, y i) s with k | k
    · rw [max_eq_right (by linarith), min_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), min_eq_right (by linarith)]; ring
  have b : ∀ J ∈ (rest c o).powerset, coef e J
      * (starGraph (legs c o y s) (legs_nonneg hy hs hs')).S J = coef e J * ∑ i ∈ J, y i :=
    fun J hJ => by
    have k : ∑ i ∈ J, y i ≤ ∑ i ∈ rest c o, y i :=
      sum_le_sum_of_subset_of_nonneg (mem_powerset.1 hJ) fun i hi _ => hy i hi
    rw [star_S, sum_compl, legs_total h, legs_rest y s (mem_powerset.1 hJ),
      min_eq_left (by linarith)]
  rw [sum_congr rfl a, sum_congr rfl b, sum_sub_distrib, sum_add_distrib, ← sum_mul, sum_q h,
    sum_width, sum_width, ← mul_sum]
  have d : ∑ i ∈ rest c o, val e (bell o i) * y i
      = ∑ i ∈ rest c o, (∑ J ∈ (rest c o).powerset with i ∈ J, coef e (insert c J)) * y i
        + ∑ i ∈ rest c o, (∑ J ∈ (rest c o).powerset with i ∈ J, coef e J) * y i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i hi => by rw [← count_o h e hi]; ring
  rw [d]; ring
end
end QGStar

#print axioms QGStar.star_S
#print axioms QGStar.count_o
#print axioms QGStar.count_c
#print axioms QGStar.lemma_star
