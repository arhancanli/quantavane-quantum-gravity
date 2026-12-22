import QGSharp

/-! # `prop:data` as a statement on valid inequalities, and the negative regions -/

namespace QGS
open Finset QG

section
variable {P ι κ : Type} [Fintype P] [DecidableEq P] [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- `T`: all parties except `A` and `B`. -/
def others (A B : P) : Finset P := univ.filter fun q => q ≠ A ∧ q ≠ B

omit [DecidableEq ι] in
/-- The coefficients of `∑ z_i S(A X_i) + ∑_{q ∈ T} d_q S(q) - ∑ b_k S(A Z_k)`. -/
def ineq (A B : P) (z : ι → ℝ) (X : ι → Finset P) (d : P → ℝ) (b : κ → ℝ) (Z : κ → Finset P)
    (R : Finset P) : ℝ :=
  ∑ i, z i * (if R = insert A (X i) then 1 else 0)
    + ∑ q ∈ others A B, d q * (if R = {q} then 1 else 0)
    - ∑ k, b k * (if R = insert A (Z k) then 1 else 0)

theorem comb_sum {I : Type} (s : Finset I) (c : I → ℝ) (R : I → Finset P) (S : Finset P → ℝ) :
    ∑ X, (∑ i ∈ s, c i * (if X = R i then 1 else 0)) * S X = ∑ i ∈ s, c i * S (R i) := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

variable (A B : P) (z : ι → ℝ) (X : ι → Finset P) (d : P → ℝ) (b : κ → ℝ) (Z : κ → Finset P)

omit [DecidableEq ι] in
theorem val_ineq (N : Network P) : val (ineq A B z X d b Z) N =
    ∑ i, z i * N.S (insert A (X i)) + ∑ q ∈ others A B, d q * N.S {q}
      - ∑ k, b k * N.S (insert A (Z k)) := by
  rw [← comb_sum univ z (fun i => insert A (X i)) N.S, ← comb_sum (others A B) d (fun q => {q}) N.S,
    ← comb_sum univ b (fun k => insert A (Z k)) N.S, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  unfold QG.val ineq
  exact Finset.sum_congr rfl fun R _ => by ring

/-- **Proposition (`prop:data`).** The inequality given by the data is valid, and its value on the
Bell pair `AB` is `∑ z_i - ∑ b_k`. (`0 ≤ z i` and `0 ≤ b k` follow from the hypotheses.) -/
theorem prop_data (hAB : A ≠ B) (p : κ → Finset ι → ℝ) (x : P → Finset ι)
    (hp : ∀ k s, 0 ≤ p k s ∧ p k s ≤ b k) (p0 : ∀ k, p k ∅ = 0) (p1 : ∀ k, p k univ = b k)
    (lip : ∀ i s, i ∉ s → ∑ k, |p k (insert i s) - p k s| ≤ z i)
    (hX : ∀ i, X i = (others A B).filter fun q => i ∈ x q)
    (hZ : ∀ k, Z k ⊆ others A B)
    (hd : ∀ q ∈ others A B, d q = ∑ k, if q ∈ Z k then b k - p k (x q) else p k (x q)) :
    Valid (ineq A B z X d b Z) ∧ val (ineq A B z X d b Z) (bell A B) = ∑ i, z i - ∑ k, b k := by
  have mo : ∀ q, q ∈ others A B ↔ q ≠ A ∧ q ≠ B := fun q => by simp [others]
  have BX : ∀ i, B ∉ insert A (X i) := fun i h => by
    rcases Finset.mem_insert.1 h with h | h
    · exact hAB h.symm
    · rw [hX i] at h
      exact ((mo B).1 (Finset.mem_filter.1 h).1).2 rfl
  have BZ : ∀ k, B ∉ insert A (Z k) := fun k h => by
    rcases Finset.mem_insert.1 h with h | h
    · exact hAB h.symm
    · exact ((mo B).1 (hZ k h)).2 rfl
  constructor
  · intro N
    let x' : P → Finset ι := fun q => if q = A then univ else if q = B then ∅ else x q
    have xA : x' A = univ := if_pos rfl
    have xB : x' B = ∅ := (if_neg hAB.symm).trans (if_pos rfl)
    have xq : ∀ q ∈ others A B, x' q = x q := fun q h =>
      (if_neg ((mo q).1 h).1).trans (if_neg ((mo q).1 h).2)
    have h := data_ineq z b p hp lip x' (fun k => insert A (Z k)) N
    have eX : ∀ i, (univ.filter fun q => i ∈ x' q) = insert A (X i) := fun i => by
      ext q
      rw [Finset.mem_filter, Finset.mem_insert, hX i, Finset.mem_filter]
      by_cases hA : q = A
      · subst hA; simp [xA]
      · by_cases hB : q = B
        · subst hB; simp [xB, hA, mo]
        · have m := (mo q).2 ⟨hA, hB⟩
          rw [xq q m]
          simp [hA, m]
    simp only [eX] at h
    have eD : ∑ q, (∑ k, if q ∈ insert A (Z k) then b k - p k (x' q) else p k (x' q)) * N.S {q}
        = ∑ q ∈ others A B, d q * N.S {q} := by
      symm
      have e1 : ∀ q ∈ others A B, d q * N.S {q} =
          (∑ k, if q ∈ insert A (Z k) then b k - p k (x' q) else p k (x' q)) * N.S {q} :=
        fun q m => by
          rw [hd q m, xq q m]
          simp only [Finset.mem_insert, ((mo q).1 m).1, false_or]
      rw [Finset.sum_congr rfl e1]
      refine Finset.sum_subset (Finset.subset_univ _) fun q _ m => ?_
      have : (∑ k, if q ∈ insert A (Z k) then b k - p k (x' q) else p k (x' q)) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hA : q = A
        · subst hA
          rw [if_pos (Finset.mem_insert_self _ _), xA, p1, sub_self]
        · have hB : q = B := by
            by_contra hB
            exact m ((mo q).2 ⟨hA, hB⟩)
          subst hB
          rw [if_neg (BZ k), xB, p0]
      rw [this, zero_mul]
    rw [eD] at h
    rw [val_ineq]
    linarith
  · rw [val_ineq]
    have s1 : ∀ R : Finset P, A ∈ R → B ∉ R → (bell A B).S R = 1 := fun R h h' => by
      rw [bell_S hAB]; simp [h, h']
    have s0 : ∀ q ∈ others A B, (bell A B).S {q} = 0 := fun q m => by
      rw [bell_S hAB]
      simp [(((mo q).1 m).1).symm, (((mo q).1 m).2).symm]
    have t1 : ∑ i, z i * (bell A B).S (insert A (X i)) = ∑ i, z i :=
      Finset.sum_congr rfl fun i _ => by
        rw [s1 _ (Finset.mem_insert_self A (X i)) (BX i), mul_one]
    have t2 : ∑ q ∈ others A B, d q * (bell A B).S {q} = 0 :=
      Finset.sum_eq_zero fun q m => by rw [s0 q m, mul_zero]
    have t3 : ∑ k, b k * (bell A B).S (insert A (Z k)) = ∑ k, b k :=
      Finset.sum_congr rfl fun k _ => by
        rw [s1 _ (Finset.mem_insert_self A (Z k)) (BZ k), mul_one]
    rw [t1, t2, t3, add_zero]

omit [DecidableEq ι] in
/-- No region of the inequality contains `B`: each region is named by the side without `B`. -/
theorem ineq_B (hAB : A ≠ B) (hX : ∀ i, B ∉ X i) (hZ : ∀ k, B ∉ Z k) (R : Finset P) (hR : B ∈ R) :
    ineq A B z X d b Z R = 0 := by
  have h1 : ∀ i, R ≠ insert A (X i) := fun i h => by
    rw [h] at hR
    exact (Finset.mem_insert.1 hR).elim (fun h => hAB h.symm) (hX i)
  have h2 : ∀ k, R ≠ insert A (Z k) := fun i h => by
    rw [h] at hR
    exact (Finset.mem_insert.1 hR).elim (fun h => hAB h.symm) (hZ i)
  have h3 : ∀ q ∈ others A B, R ≠ {q} := fun q m h => by
    rw [h, Finset.mem_singleton] at hR
    exact (Finset.mem_filter.1 m).2.2 hR.symm
  unfold ineq
  rw [Finset.sum_eq_zero fun i _ => by rw [if_neg (h1 i), mul_zero],
    Finset.sum_eq_zero fun q m => by rw [if_neg (h3 q m), mul_zero],
    Finset.sum_eq_zero fun k _ => by rw [if_neg (h2 k), mul_zero]]
  simp

omit [DecidableEq ι] in
/-- The negative regions are exactly the regions `A Z_k`. -/
theorem ineq_neg (hz : ∀ i, 0 ≤ z i) (hd : ∀ q, 0 ≤ d q) (hb : ∀ k, 0 < b k)
    (hXZ : ∀ i k, insert A (Z k) ≠ insert A (X i)) (R : Finset P) :
    ineq A B z X d b Z R < 0 ↔ ∃ k, R = insert A (Z k) := by
  have ite0 : ∀ (c : ℝ) (Q : Prop) [Decidable Q], 0 ≤ c → 0 ≤ c * (if Q then 1 else 0) :=
    fun c Q _ h => mul_nonneg h (by split_ifs <;> norm_num)
  constructor
  · intro h
    by_contra hc
    push Not at hc
    unfold ineq at h
    rw [Finset.sum_eq_zero (s := univ) (f := fun k => b k * (if R = insert A (Z k) then 1 else 0))
      fun k _ => by rw [if_neg (hc k), mul_zero]] at h
    have h1 := Finset.sum_nonneg fun i (_ : i ∈ (univ : Finset ι)) =>
      ite0 (z i) (R = insert A (X i)) (hz i)
    have h2 := Finset.sum_nonneg fun q (_ : q ∈ others A B) => ite0 (d q) (R = {q}) (hd q)
    linarith
  · rintro ⟨k, rfl⟩
    unfold ineq
    have h3 : ∀ q ∈ others A B, insert A (Z k) ≠ {q} := fun q m h => by
      have := Finset.mem_insert_self A (Z k)
      rw [h, Finset.mem_singleton] at this
      exact (Finset.mem_filter.1 m).2.1 this.symm
    rw [Finset.sum_eq_zero fun i _ => by rw [if_neg (hXZ i k), mul_zero],
      Finset.sum_eq_zero fun q m => by rw [if_neg (h3 q m), mul_zero]]
    have h4 := Finset.single_le_sum (f := fun j => b j * (if insert A (Z k) = insert A (Z j)
      then (1 : ℝ) else 0)) (fun j _ => ite0 (b j) _ (hb j).le) (Finset.mem_univ k)
    simp only [if_true, mul_one] at h4
    linarith [hb k]
end
end QGS

#print axioms QGS.prop_data
#print axioms QGS.ineq_neg
