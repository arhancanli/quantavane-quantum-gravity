import QGGraph

/-! # Inequality (*) of Theorem W, as a sum over pairs of vertices -/

namespace QGW
open Finset QG

section
variable {V : Type} [Fintype V] [DecidableEq V] {w : V → V → ℝ}

theorem cut_eq (w : V → V → ℝ) (U : Finset V) :
    cut w U = ∑ u, ∑ v, w u v * (if u ∈ U ∧ v ∉ U then 1 else 0) := by
  rw [cut_if]; simp only [mul_ite, mul_one, mul_zero]

/-- A weighted sum over ordered pairs is `≤ 0` if the two orders of every edge add up to `≤ 0`. -/
theorem pair_le (hs : ∀ u v, w u v = w v u) (h0 : ∀ u v, 0 ≤ w u v) (f : V → V → ℝ)
    (h : ∀ u v, 0 < w u v → f u v + f v u ≤ 0) : ∑ u, ∑ v, w u v * f u v ≤ 0 := by
  have e1 : ∑ u, ∑ v, w u v * f u v = ∑ u, ∑ v, w u v * f v u := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [hs]
  have e2 : ∑ u, ∑ v, w u v * (f u v + f v u) ≤ 0 :=
    Finset.sum_nonpos fun u _ => Finset.sum_nonpos fun v _ => by
      rcases (h0 u v).eq_or_lt with h1 | h1
      · rw [← h1]; simp
      · exact mul_nonpos_of_nonneg_of_nonpos h1.le (h u v h1)
  simp only [mul_add, Finset.sum_add_distrib] at e2
  linarith

/-- Submodularity in the form used here: `|dU| + |dK| ≥ |d(U - K)| + |d(K - U)|`. -/
theorem posimod (hs : ∀ u v, w u v = w v u) (h0 : ∀ u v, 0 ≤ w u v) (U K : Finset V) :
    cut w (U \ K) + cut w (K \ U) ≤ cut w U + cut w K := by
  have := pair_le hs h0 (fun u v => (if u ∈ U \ K ∧ v ∉ U \ K then 1 else 0)
    + (if u ∈ K \ U ∧ v ∉ K \ U then 1 else 0) - (if u ∈ U ∧ v ∉ U then 1 else 0)
    - (if u ∈ K ∧ v ∉ K then 1 else 0)) (fun u v _ => by
      by_cases a : u ∈ U <;> by_cases b : v ∈ U <;> by_cases c : u ∈ K <;> by_cases d : v ∈ K <;>
        simp [a, b, c, d] <;> norm_num)
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← cut_eq] at this
  linarith

/-- The change of a cut when a set `M` outside `C` is added to it. -/
theorem cut_union (hs : ∀ u v, w u v = w v u) (h0 : ∀ u v, 0 ≤ w u v) (C M : Finset V)
    (h : ∀ v ∈ M, v ∉ C) : cut w (C ∪ M) ≤ cut w C + ∑ v, ∑ u, w v u * (if v ∈ M then
      ((if u ∉ C ∧ u ∉ M then 1 else 0) - (if u ∈ C then 1 else 0)) else 0) := by
  have := pair_le hs h0 (fun u v => (if u ∈ C ∪ M ∧ v ∉ C ∪ M then 1 else 0)
    - (if u ∈ C ∧ v ∉ C then 1 else 0) - (if u ∈ M then
      ((if v ∉ C ∧ v ∉ M then 1 else 0) - (if v ∈ C then 1 else 0)) else 0)) (fun u v _ => by
      have hu := h u
      have hv := h v
      by_cases a : u ∈ M <;> by_cases b : v ∈ M <;> by_cases c : u ∈ C <;> by_cases d : v ∈ C <;>
        simp_all)
  simp only [mul_sub, Finset.sum_sub_distrib, ← cut_eq] at this
  linarith

/-- Tightness, summed over the groups of vertices with the same cut `D v`. -/
theorem group (hs : ∀ u v, w u v = w v u) (h0 : ∀ u v, 0 ≤ w u v) (D : V → Finset V)
    (M : Finset V) (h : ∀ v ∈ M, v ∉ D v)
    (tight : ∀ v, ∀ M' ⊆ M, cut w (D v) ≤ cut w (D v ∪ M')) :
    0 ≤ ∑ v, ∑ u, w v u * (if v ∈ M then ((if u ∉ D v ∧ ¬ (u ∈ M ∧ D u = D v) then 1 else 0)
      - (if u ∈ D v then 1 else 0)) else 0) := by
  classical
  have e0 : ∀ F : V → V → ℝ, ∀ M' : Finset V, (∑ v, ∑ u, w v u * (if v ∈ M' then F v u else 0))
      = ∑ v ∈ M', ∑ u, w v u * F v u := by
    intro F M'
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun v => v ∈ M')]
    have z : ∑ v ∈ univ.filter (fun v => v ∉ M'), ∑ u, w v u * (if v ∈ M' then F v u else 0) = 0 :=
      Finset.sum_eq_zero fun v hv => Finset.sum_eq_zero fun u _ => by
        rw [if_neg (Finset.mem_filter.1 hv).2, mul_zero]
    rw [z, add_zero]
    have : univ.filter (fun v => v ∈ M') = M' := by ext; simp
    rw [this]
    exact Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun u _ => by rw [if_pos hv]
  rw [e0 (fun v u => (if u ∉ D v ∧ ¬ (u ∈ M ∧ D u = D v) then 1 else 0)
      - (if u ∈ D v then 1 else 0)),
    ← Finset.sum_fiberwise_of_maps_to (t := M.image D) (g := D)
      (fun v hv => Finset.mem_image_of_mem D hv)]
  refine Finset.sum_nonneg fun C hC => ?_
  obtain ⟨v₀, -, rfl⟩ := Finset.mem_image.1 hC
  have t := tight v₀ (M.filter fun v => D v = D v₀) (Finset.filter_subset _ _)
  have c := cut_union hs h0 (D v₀) (M.filter fun v => D v = D v₀) (fun v hv => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hv
    rw [← h2]; exact h v h1)
  rw [e0 (fun v u => (if u ∉ D v₀ ∧ u ∉ M.filter (fun v => D v = D v₀) then 1 else 0)
      - (if u ∈ D v₀ then 1 else 0))] at c
  have e : ∑ v ∈ M.filter (fun v => D v = D v₀), ∑ u, w v u * ((if u ∉ D v ∧ ¬ (u ∈ M ∧ D u = D v)
      then 1 else 0) - (if u ∈ D v then 1 else 0)) = ∑ v ∈ M.filter (fun v => D v = D v₀),
      ∑ u, w v u * ((if u ∉ D v₀ ∧ u ∉ M.filter (fun v => D v = D v₀) then (1 : ℝ) else 0)
      - (if u ∈ D v₀ then 1 else 0)) := by
    refine Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun u _ => ?_
    rw [(Finset.mem_filter.1 hv).2]
    simp only [Finset.mem_filter]
  rw [e]
  linarith

/-- The number of ends of the edge `xy` (`x` in `R`, `y` in `K - R`) whose cut `L` crosses the
edge backwards, that is, contains `y` and not `x`. -/
def rev (L : V → Finset V) (x y : V) : ℝ :=
  (if x ∉ L x ∧ y ∈ L x then 1 else 0) + (if y ∈ L y ∧ x ∉ L y then 1 else 0)

/-- The table of the 25 positions of a pair of adjacent vertices `u, v` behind `inequality_star`. -/
theorem table (K R M₁ M₂ P Q : Finset V) (a b u v : V) (haR : a ∈ R) (hbR : b ∉ R) (hRK : R ⊆ K)
    (hbK : b ∈ K) (L : V → Finset V) (La : ∀ v, a ∈ L v) (Lb : ∀ v, b ∉ L v)
    (m₁ : ∀ v, v ∈ M₁ ↔ v ∈ R ∧ v ≠ a ∧ v ∉ L v) (m₂ : ∀ v, v ∈ M₂ ↔ v ∈ K ∧ v ∉ R ∧ v ≠ b ∧ v ∈ L v)
    (mP : ∀ v, v ∈ P ↔ v ∈ R ∧ (v = a ∨ v ∈ L v)) (mQ : ∀ v, v ∈ Q ↔ v ∈ K ∧ v ∉ R ∧ (v = b ∨ v ∉ L v))
    (s₁ : u ∈ R → v ∈ R → u ≠ a → v ≠ a → L u = L v)
    (s₂ : u ∈ K → v ∈ K → u ∉ R → v ∉ R → u ≠ b → v ≠ b → L u = L v)
    (d₁ : u ∈ R → v ∈ K → v ∉ R → u ≠ a ∧ v ≠ b) (d₂ : v ∈ R → u ∈ K → u ∉ R → v ≠ a ∧ u ≠ b) :
    ((if u ∈ P ∧ v ∉ P then (1 : ℝ) else 0)
    + (if u ∈ Q ∧ v ∉ Q then 1 else 0) - (if u ∈ K ∧ v ∉ K then 1 else 0)
    + (if u ∈ M₁ then ((if v ∉ L u ∧ ¬ (v ∈ M₁ ∧ L v = L u) then 1 else 0)
      - (if v ∈ L u then 1 else 0)) else 0)
    + (if u ∈ M₂ then ((if v ∉ (L u)ᶜ ∧ ¬ (v ∈ M₂ ∧ (L v)ᶜ = (L u)ᶜ) then 1 else 0)
      - (if v ∈ (L u)ᶜ then 1 else 0)) else 0)
    - 2 * (if u ∈ R ∧ v ∈ K ∧ v ∉ R then 1 - rev L u v else 0)) +
    ((if v ∈ P ∧ u ∉ P then 1 else 0)
    + (if v ∈ Q ∧ u ∉ Q then 1 else 0) - (if v ∈ K ∧ u ∉ K then 1 else 0)
    + (if v ∈ M₁ then ((if u ∉ L v ∧ ¬ (u ∈ M₁ ∧ L u = L v) then 1 else 0)
      - (if u ∈ L v then 1 else 0)) else 0)
    + (if v ∈ M₂ then ((if u ∉ (L v)ᶜ ∧ ¬ (u ∈ M₂ ∧ (L u)ᶜ = (L v)ᶜ) then 1 else 0)
      - (if u ∈ (L v)ᶜ then 1 else 0)) else 0)
    - 2 * (if v ∈ R ∧ u ∈ K ∧ u ∉ R then 1 - rev L v u else 0)) ≤ 0 := by
  have pos : ∀ x, ((x ∈ K) = False ∧ (x ∈ R) = False ∧ (x = a) = False ∧ (x = b) = False) ∨
      ((x ∈ K) = True ∧ (x ∈ R) = True ∧ (x = a) = True ∧ (x = b) = False) ∨
      ((x ∈ K) = True ∧ (x ∈ R) = False ∧ (x = a) = False ∧ (x = b) = True) ∨
      ((x ∈ K) = True ∧ (x ∈ R) = True ∧ (x = a) = False ∧ (x = b) = False) ∨
      ((x ∈ K) = True ∧ (x ∈ R) = False ∧ (x = a) = False ∧ (x = b) = False) := by
    intro x
    have h1 : x = a → x ∈ R := fun h => h ▸ haR
    have h2 : x = b → x ∉ R := fun h => h ▸ hbR
    have h3 : x = b → x ∈ K := fun h => h ▸ hbK
    have h4 : x ∈ R → x ∈ K := fun h => hRK h
    clear * - h1 h2 h3 h4
    by_cases x = a <;> by_cases x = b <;> by_cases x ∈ R <;> by_cases x ∈ K <;> simp_all
  have a1 : ∀ x y, (x = a) = True → x ∈ L y := fun x y h => by rw [of_eq_true h]; exact La y
  have b1 : ∀ x y, (x = b) = True → x ∉ L y := fun x y h => by rw [of_eq_true h]; exact Lb y
  have a11 := a1 u u; have a12 := a1 u v; have a21 := a1 v u; have a22 := a1 v v
  have b11 := b1 u u; have b12 := b1 u v; have b21 := b1 v u; have b22 := b1 v v
  have pu := pos u
  have pv := pos v
  simp only [m₁, m₂, mP, mQ, rev, compl_inj_iff, Finset.mem_compl, not_not, ne_eq] at *
  clear haR hbR hRK hbK La Lb m₁ m₂ mP mQ a1 b1 pos
  rcases pu with ⟨k1, r1, e1, f1⟩ | ⟨k1, r1, e1, f1⟩ | ⟨k1, r1, e1, f1⟩ | ⟨k1, r1, e1, f1⟩ |
    ⟨k1, r1, e1, f1⟩ <;>
  rcases pv with ⟨k2, r2, e2, f2⟩ | ⟨k2, r2, e2, f2⟩ | ⟨k2, r2, e2, f2⟩ | ⟨k2, r2, e2, f2⟩ |
    ⟨k2, r2, e2, f2⟩ <;>
  simp only [k1, r1, e1, f1, k2, r2, e2, f2, true_and, false_and, and_true, and_false, not_true,
    not_false_iff, true_or, false_or, if_true, if_false, forall_true_left, true_implies,
    false_implies, sub_zero, add_zero, zero_add, zero_sub, mul_zero] at * <;>
  clear k1 r1 e1 f1 k2 r2 e2 f2
  all_goals first
    | done
    | exact d₁.elim
    | exact d₂.elim
    | (by_cases uu : u ∈ L u <;> by_cases uv : v ∈ L u <;> by_cases vu : u ∈ L v <;>
        by_cases vv : v ∈ L v <;> simp_all <;> norm_num)

/-- **Inequality (*)**, vertex form. `K` contains `a` and `b`, `R ⊆ K` contains `a` and not `b`,
no edge joins `a` to `K - R` or `b` to `R`. Every vertex `v` has a cut `L v` with `a` inside and `b`
outside which is not improved by moving vertices of `K - {a, b}`; adjacent vertices on the same
side of `R` have the same cut. Then there are two sets `P ∋ a`, `Q ∋ b` in `K` with
`|dP| + |dQ| - |dK| ≤ 2 (c(D) - sum of rev)`, the sum being over the edges `D` from `R` to `K - R`. -/
theorem inequality_star (hs : ∀ u v, w u v = w v u) (h0 : ∀ u v, 0 ≤ w u v) (K R : Finset V) (a b : V)
    (haR : a ∈ R) (hbR : b ∉ R) (hRK : R ⊆ K) (hbK : b ∈ K) (L : V → Finset V)
    (La : ∀ v, a ∈ L v) (Lb : ∀ v, b ∉ L v)
    (tight : ∀ v, ∀ M : Finset V, M ⊆ K → a ∉ M → b ∉ M →
      cut w (L v) ≤ cut w (L v ∪ M) ∧ cut w (L v) ≤ cut w (L v \ M))
    (same₁ : ∀ x y, x ∈ R → y ∈ R → x ≠ a → y ≠ a → 0 < w x y → L x = L y)
    (same₂ : ∀ x y, x ∈ K → y ∈ K → x ∉ R → y ∉ R → x ≠ b → y ≠ b → 0 < w x y → L x = L y)
    (hD : ∀ x y, x ∈ R → y ∈ K → y ∉ R → 0 < w x y → x ≠ a ∧ y ≠ b) :
    ∃ P Q : Finset V, a ∈ P ∧ b ∉ P ∧ b ∈ Q ∧ a ∉ Q ∧ P ⊆ K ∧ Q ⊆ K ∧
      cut w P + cut w Q - cut w K ≤
        2 * ∑ x, ∑ y, w x y * (if x ∈ R ∧ y ∈ K ∧ y ∉ R then 1 - rev L x y else 0) := by
  classical
  obtain ⟨M₁, m₁⟩ : ∃ S : Finset V, ∀ v, v ∈ S ↔ v ∈ R ∧ v ≠ a ∧ v ∉ L v :=
    ⟨R.filter fun v => v ≠ a ∧ v ∉ L v, fun v => by simp⟩
  obtain ⟨M₂, m₂⟩ : ∃ S : Finset V, ∀ v, v ∈ S ↔ v ∈ K ∧ v ∉ R ∧ v ≠ b ∧ v ∈ L v :=
    ⟨K.filter fun v => v ∉ R ∧ v ≠ b ∧ v ∈ L v, fun v => by simp⟩
  obtain ⟨P, mP⟩ : ∃ S : Finset V, ∀ v, v ∈ S ↔ v ∈ R ∧ (v = a ∨ v ∈ L v) :=
    ⟨R.filter fun v => v = a ∨ v ∈ L v, fun v => by simp⟩
  obtain ⟨Q, mQ⟩ : ∃ S : Finset V, ∀ v, v ∈ S ↔ v ∈ K ∧ v ∉ R ∧ (v = b ∨ v ∉ L v) :=
    ⟨K.filter fun v => v ∉ R ∧ (v = b ∨ v ∉ L v), fun v => by simp⟩
  have hab : a ≠ b := fun h => hbR (h ▸ haR)
  refine ⟨P, Q, (mP a).2 ⟨haR, .inl rfl⟩, fun h => hbR ((mP b).1 h).1,
    (mQ b).2 ⟨hbK, hbR, .inl rfl⟩, fun h => ((mQ a).1 h).2.1 haR,
    fun v hv => hRK ((mP v).1 hv).1, fun v hv => ((mQ v).1 hv).1, ?_⟩
  have t₁ := group hs h0 L M₁ (fun v hv => ((m₁ v).1 hv).2.2) (fun v M' hM' =>
    (tight v M' (fun x hx => hRK ((m₁ x).1 (hM' hx)).1) (fun h => ((m₁ a).1 (hM' h)).2.1 rfl)
      (fun h => hbR ((m₁ b).1 (hM' h)).1)).1)
  have t₂ := group hs h0 (fun v => (L v)ᶜ) M₂ (fun v hv => by simpa using ((m₂ v).1 hv).2.2.2)
    (fun v M' hM' => by
      have := (tight v M' (fun x hx => ((m₂ x).1 (hM' hx)).1)
        (fun h => ((m₂ a).1 (hM' h)).2.1 haR) (fun h => ((m₂ b).1 (hM' h)).2.2.1 rfl)).2
      rw [cut_compl hs, ← cut_compl hs ((L v)ᶜ ∪ M')]
      have e : ((L v)ᶜ ∪ M')ᶜ = L v \ M' := by ext x; simp
      rwa [e])
  have key := pair_le hs h0 (fun u v => (if u ∈ P ∧ v ∉ P then 1 else 0)
    + (if u ∈ Q ∧ v ∉ Q then 1 else 0) - (if u ∈ K ∧ v ∉ K then 1 else 0)
    + (if u ∈ M₁ then ((if v ∉ L u ∧ ¬ (v ∈ M₁ ∧ L v = L u) then 1 else 0)
      - (if v ∈ L u then 1 else 0)) else 0)
    + (if u ∈ M₂ then ((if v ∉ (L u)ᶜ ∧ ¬ (v ∈ M₂ ∧ (L v)ᶜ = (L u)ᶜ) then 1 else 0)
      - (if v ∈ (L u)ᶜ then 1 else 0)) else 0)
    - 2 * (if u ∈ R ∧ v ∈ K ∧ v ∉ R then 1 - rev L u v else 0)) (by
    intro u v huv
    have hvu : 0 < w v u := by rwa [hs v u]
    exact table K R M₁ M₂ P Q a b u v haR hbR hRK hbK L La Lb m₁ m₂ mP mQ
      (fun h1 h2 h3 h4 => same₁ u v h1 h2 h3 h4 huv)
      (fun h1 h2 h3 h4 h5 h6 => same₂ u v h1 h2 h3 h4 h5 h6 huv)
      (fun h1 h2 h3 => hD u v h1 h2 h3 huv) (fun h1 h2 h3 => hD v u h1 h2 h3 hvu))
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← cut_eq] at key
  simp only [mul_left_comm _ (2 : ℝ), ← Finset.mul_sum] at key
  linarith
end
end QGW
