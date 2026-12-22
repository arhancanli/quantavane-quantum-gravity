import QGThmA

/-! # Graphs given by a list of edges; certificates for minimum cuts

`E` is a list of triples `(a, b, c)`: an edge `ab` of weight `c`. An upper bound for an entropy is
certified by a cut (the set of vertices is given by the bits of a number), a lower bound by a flow (one
integer for each edge of the list, positive from `a` to `b`). -/

namespace QGS
open Finset QG

section
variable {n : ℕ}

/-- Weight of the pair `u v`: total weight of the edges between `u` and `v`. -/
def gwN (E : List (Fin n × Fin n × ℕ)) (u v : Fin n) : ℕ :=
  (E.map fun e => if (u = e.1 ∧ v = e.2.1) ∨ (u = e.2.1 ∧ v = e.1) then e.2.2 else 0).sum

def gw (E : List (Fin n × Fin n × ℕ)) (u v : Fin n) : ℝ := (gwN E u v : ℝ)

theorem gw_symm (E : List (Fin n × Fin n × ℕ)) (u v : Fin n) : gw E u v = gw E v u := by
  unfold gw gwN
  congr 3
  funext e
  refine if_congr ?_ rfl rfl
  constructor <;> rintro (⟨h, h'⟩ | ⟨h, h'⟩) <;> simp [h, h']

theorem cut_single (a b : Fin n) (c : ℝ) (U : Finset (Fin n)) :
    cut (fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then c else 0) U =
      if (a ∈ U ↔ b ∈ U) then 0 else c := by
  rw [cut_if]
  have t : ∀ u v : Fin n, (if u ∈ U ∧ v ∉ U then (if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then c
      else 0) else 0) = (if u = a then (if v = b then (if a ∈ U ∧ b ∉ U then c else 0) else 0) else 0)
        + (if u = b then (if v = a then (if b ∈ U ∧ a ∉ U then c else 0) else 0) else 0) := by
    intro u v
    by_cases ab : a = b
    · subst ab
      by_cases u1 : u = a
      · subst u1
        by_cases v1 : v = u
        · subst v1; simp
        · simp [v1]
      · simp [u1]
    · have ba : ¬ b = a := fun h => ab h.symm
      by_cases u1 : u = a
      · subst u1
        by_cases v1 : v = b
        · subst v1; simp [ab, ba]
        · simp [ab, v1]
      · by_cases u2 : u = b
        · subst u2
          by_cases v1 : v = a
          · subst v1; simp [ab, ba]
          · simp [ba, v1]
        · simp [u1, u2]
  simp only [t, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero,
    Finset.sum_ite_irrel]
  by_cases a1 : a ∈ U <;> by_cases b1 : b ∈ U <;> simp [a1, b1]

theorem cut_nil (U : Finset (Fin n)) : cut (gw []) U = 0 := by
  simp [cut, gw, gwN]

theorem cut_cons (e : Fin n × Fin n × ℕ) (E : List (Fin n × Fin n × ℕ)) (U : Finset (Fin n)) :
    cut (gw (e :: E)) U = (if (e.1 ∈ U ↔ e.2.1 ∈ U) then 0 else (e.2.2 : ℝ)) + cut (gw E) U := by
  rw [← cut_single, ← cut_add]
  congr 1
  funext u v
  simp only [gw, gwN, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_ite, Nat.cast_zero]

/-- The graph with edge list `E` and terminals `term`. -/
def net {P : Type} (E : List (Fin n × Fin n × ℕ)) (term : P → Fin n)
    (inj : Function.Injective term) : Network P where
  V := Fin n
  w := gw E
  w_symm := gw_symm E
  w_nonneg _ _ := Nat.cast_nonneg _
  term := term
  term_inj := inj

/-- The set of vertices given by the bits of `M`. -/
def bits (M : ℕ) : Finset (Fin n) := univ.filter fun v => M.testBit v = true

/-- Weight of the cut `bits M`. -/
def cutN : List (Fin n × Fin n × ℕ) → ℕ → ℕ
  | [], _ => 0
  | e :: E, M => (if M.testBit e.1 = M.testBit e.2.1 then 0 else e.2.2) + cutN E M

theorem cut_bits (E : List (Fin n × Fin n × ℕ)) (M : ℕ) : cut (gw E) (bits M) = (cutN E M : ℝ) := by
  induction E with
  | nil => rw [cut_nil]; simp [cutN]
  | cons e E ih =>
    rw [cut_cons, ih, cutN, Nat.cast_add]
    congr 1
    have h : ((e.1 ∈ bits M) ↔ (e.2.1 ∈ bits M)) ↔ M.testBit e.1 = M.testBit e.2.1 := by
      simp only [bits, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Bool.eq_iff_iff.symm
    rw [Nat.cast_ite, Nat.cast_zero]
    exact if_congr h rfl rfl

/-- Net flow out of the vertex `v`. -/
def out : List (Fin n × Fin n × ℕ) → List ℤ → Fin n → ℤ
  | e :: E, f :: F, v => (if v = e.1 then f else 0) - (if v = e.2.1 then f else 0) + out E F v
  | _, _, _ => 0

/-- The flow respects the weights. -/
def capOK : List (Fin n × Fin n × ℕ) → List ℤ → Bool
  | e :: E, f :: F => decide (f.natAbs ≤ e.2.2) && capOK E F
  | _, _ => true

theorem gw_nonneg (E : List (Fin n × Fin n × ℕ)) (u v : Fin n) : 0 ≤ gw E u v := Nat.cast_nonneg _

theorem flow_le_cut (E : List (Fin n × Fin n × ℕ)) (U : Finset (Fin n)) : ∀ F : List ℤ,
    capOK E F = true → ((∑ v ∈ U, out E F v : ℤ) : ℝ) ≤ cut (gw E) U := by
  induction E with
  | nil =>
    intro F _
    rw [cut_nil]
    simp [out]
  | cons e E ih =>
    intro F hF
    cases F with
    | nil => simpa [out] using cut_nonneg (gw_nonneg (e :: E)) U
    | cons f F =>
      simp only [capOK, Bool.and_eq_true, decide_eq_true_eq] at hF
      have h1 := ih F hF.2
      have h2 : |(f : ℝ)| ≤ (e.2.2 : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        exact_mod_cast hF.1
      have h3 := abs_le.1 h2
      rw [cut_cons]
      simp only [out, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq']
      push_cast
      push_cast at h1
      by_cases a : e.1 ∈ U <;> by_cases b : e.2.1 ∈ U <;> simp [a, b] <;> linarith

variable {P : Type} [Fintype P] [DecidableEq P]
variable (E : List (Fin n × Fin n × ℕ)) (term : P → Fin n) (inj : Function.Injective term)

/-- Upper bound for an entropy from a cut. -/
theorem S_le_cut (X : Finset P) (M : ℕ) (h : ∀ p, M.testBit (term p) = decide (p ∈ X)) :
    (net E term inj).S X ≤ (cutN E M : ℝ) := by
  rw [← cut_bits]
  refine (net E term inj).S_le (U := bits M) fun p => ?_
  change term p ∈ bits M ↔ p ∈ X
  simp only [bits, Finset.mem_filter, Finset.mem_univ, true_and, h p, decide_eq_true_eq]

/-- Lower bound for an entropy from a flow. -/
theorem flow_le_S (X : Finset P) (F : List ℤ) (c : ℕ) (hF : capOK E F = true)
    (h0 : ∀ v, out E F v = 0 ∨ ∃ p, term p = v) (hc : (c : ℤ) ≤ ∑ p ∈ X, out E F (term p)) :
    (c : ℝ) ≤ (net E term inj).S X := by
  suffices main : ∀ U : Finset (Fin n), (∀ p, term p ∈ U ↔ p ∈ X) → (c : ℝ) ≤ cut (gw E) U from
    (net E term inj).le_S main
  intro U hU
  refine le_trans ?_ (flow_le_cut E U F hF)
  have e : ∑ v ∈ U, out E F v = ∑ p ∈ X, out E F (term p) := by
    rw [← Finset.sum_image (f := out E F) (g := term) (s := X) fun a _ b _ h => inj h]
    symm
    refine Finset.sum_subset (fun v hv => ?_) fun v hv hn => ?_
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
      exact (hU p).2 hp
    · rcases h0 v with h | ⟨p, rfl⟩
      · exact h
      · exact absurd (Finset.mem_image_of_mem term ((hU p).1 hv)) hn
  rw [e]
  exact_mod_cast hc
end
end QGS

#print axioms QGS.S_le_cut
#print axioms QGS.flow_le_S
