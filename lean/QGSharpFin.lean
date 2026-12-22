import QGSharpData
import QGSharpNet

/-! # The same statements for integer data, in a form that `decide` can check -/

namespace QGS
open Finset QG

/-- Number of a cube vertex: the binary number whose digit `i` (from the right) is 1 iff `i ∈ s`. -/
def code {m : ℕ} (s : Finset (Fin m)) : ℕ := ∑ i ∈ s, 2 ^ i.val

/-- The cube vertex with number `a`. -/
def vert {m : ℕ} (a : ℕ) : Finset (Fin m) := univ.filter fun i => a.testBit i = true

section
variable {P ι κ : Type} [Fintype P] [DecidableEq P] [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The inequality with coefficients in `ℕ`. -/
def ineqN (A B : P) (z : ι → ℕ) (X : ι → Finset P) (d : P → ℕ) (b : κ → ℕ) (Z : κ → Finset P) :
    Finset P → ℝ :=
  ineq A B (fun i => (z i : ℝ)) X (fun q => (d q : ℝ)) (fun k => (b k : ℝ)) Z

variable (A B : P) (z : ι → ℕ) (X : ι → Finset P) (d : P → ℕ) (b : κ → ℕ) (Z : κ → Finset P)

theorem nat_data (hAB : A ≠ B) (p : κ → Finset ι → ℕ) (x : P → Finset ι)
    (hp : ∀ k s, p k s ≤ b k) (p0 : ∀ k, p k ∅ = 0) (p1 : ∀ k, p k univ = b k)
    (lip : ∀ i s, i ∉ s → ∑ k, ((p k (insert i s) : ℤ) - (p k s : ℤ)).natAbs ≤ z i)
    (hX : ∀ i, X i = (others A B).filter fun q => i ∈ x q)
    (hZ : ∀ k, Z k ⊆ others A B)
    (hd : ∀ q ∈ others A B, d q = ∑ k, if q ∈ Z k then b k - p k (x q) else p k (x q)) :
    Valid (ineqN A B z X d b Z) ∧
      val (ineqN A B z X d b Z) (bell A B) = ((∑ i, z i : ℕ) : ℝ) - ((∑ k, b k : ℕ) : ℝ) := by
  have hp' : ∀ k s, (0 : ℝ) ≤ (p k s : ℝ) ∧ (p k s : ℝ) ≤ (b k : ℝ) := fun k s =>
    ⟨Nat.cast_nonneg _, Nat.cast_le.2 (hp k s)⟩
  have p0' : ∀ k, (p k ∅ : ℝ) = 0 := fun k => by rw [p0 k, Nat.cast_zero]
  have p1' : ∀ k, (p k univ : ℝ) = (b k : ℝ) := fun k => by rw [p1 k]
  have lip' : ∀ i s, i ∉ s → ∑ k, |(p k (insert i s) : ℝ) - (p k s : ℝ)| ≤ (z i : ℝ) :=
    fun i s his => by
      have h1 : ((∑ k, ((p k (insert i s) : ℤ) - (p k s : ℤ)).natAbs : ℕ) : ℝ) ≤ (z i : ℝ) :=
        Nat.cast_le.2 (lip i s his)
      refine le_trans (le_of_eq ?_) h1
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  have hd' : ∀ q ∈ others A B, (d q : ℝ) =
      ∑ k, if q ∈ Z k then (b k : ℝ) - (p k (x q) : ℝ) else (p k (x q) : ℝ) := fun q m => by
    rw [hd q m, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : q ∈ Z k
    · rw [if_pos h, if_pos h, Nat.cast_sub (hp k _)]
    · rw [if_neg h, if_neg h]
  have h := prop_data A B (fun i => (z i : ℝ)) X (fun q => (d q : ℝ)) (fun k => (b k : ℝ)) Z hAB
    (fun k s => (p k s : ℝ)) x hp' p0' p1' lip' hX hZ hd'
  rw [Nat.cast_sum, Nat.cast_sum]
  exact h

omit [DecidableEq ι] in
/-- Upper bounds for the positive and lower bounds for the negative regions give `val ≤ 0`. -/
theorem val_nonpos (N : Network P) (uX : ι → ℕ) (uS : P → ℕ) (lZ : κ → ℕ)
    (h1 : ∀ i, N.S (insert A (X i)) ≤ (uX i : ℝ)) (h2 : ∀ q, N.S {q} ≤ (uS q : ℝ))
    (h3 : ∀ k, (lZ k : ℝ) ≤ N.S (insert A (Z k)))
    (h : ∑ i, z i * uX i + ∑ q ∈ others A B, d q * uS q ≤ ∑ k, b k * lZ k) :
    val (ineqN A B z X d b Z) N ≤ 0 := by
  unfold ineqN
  rw [val_ineq]
  have a := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset ι)) =>
    mul_le_mul_of_nonneg_left (h1 i) (Nat.cast_nonneg (α := ℝ) (z i))
  have b' := Finset.sum_le_sum fun q (_ : q ∈ others A B) =>
    mul_le_mul_of_nonneg_left (h2 q) (Nat.cast_nonneg (α := ℝ) (d q))
  have c := Finset.sum_le_sum fun k (_ : k ∈ (univ : Finset κ)) =>
    mul_le_mul_of_nonneg_left (h3 k) (Nat.cast_nonneg (α := ℝ) (b k))
  have h' : ((∑ i, z i * uX i + ∑ q ∈ others A B, d q * uS q : ℕ) : ℝ) ≤
      ((∑ k, b k * lZ k : ℕ) : ℝ) := Nat.cast_le.2 h
  simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul] at h'
  linarith

/-- A cut and a flow of the same value determine an entropy. -/
theorem S_eq {n : ℕ} (E : List (Fin n × Fin n × ℕ)) (term : P → Fin n)
    (inj : Function.Injective term) (R : Finset P) (M : ℕ) (F : List ℤ) (c : ℕ)
    (h : ∀ p, M.testBit (term p) = decide (p ∈ R)) (hM : cutN E M = c) (hF : capOK E F = true)
    (h0 : ∀ v, out E F v = 0 ∨ ∃ p, term p = v) (hc : (c : ℤ) ≤ ∑ p ∈ R, out E F (term p)) :
    (net E term inj).S R = (c : ℝ) :=
  le_antisymm (by rw [← hM]; exact S_le_cut E term inj R M h) (flow_le_S E term inj R F c hF h0 hc)
end
end QGS

#print axioms QGS.nat_data
#print axioms QGS.val_nonpos
#print axioms QGS.S_eq
