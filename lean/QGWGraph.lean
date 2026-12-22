import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.SetTheory.Cardinal.Finite

/-! # Graphs with at most one loop in each connected component

`AtMostOneLoop G`: every connected component has at most as many edges as vertices. This is
equivalent to the existence of a map `p` with `p x = y` or `p y = x` for every edge `xy`
(each edge is assigned to one of its ends, different edges to different ends). -/

namespace QGW

/-- Every connected component of `G` has at most as many edges as vertices
(cyclomatic number at most one). -/
def AtMostOneLoop {α : Type} (G : SimpleGraph α) : Prop :=
  ∀ C : G.ConnectedComponent, Nat.card C.toSimpleGraph.edgeSet ≤ Nat.card C

/-- In a tree with root `a`, let every other vertex point to its neighbour towards `a`. -/
theorem tree_pointer {β : Type} [Finite β] {T : SimpleGraph β} (hT : T.IsTree) (a : β) :
    ∃ q : β → β, ∀ x y, T.Adj x y → (x ≠ a ∧ q x = y) ∨ (y ≠ a ∧ q y = x) := by
  classical
  cases nonempty_fintype β
  have h1 : ∀ v, v ≠ a → ∃ u, T.Adj v u ∧ T.dist u a < T.dist v a := by
    intro v hv
    obtain ⟨W, hW⟩ := hT.connected.exists_walk_length_eq_dist v a
    cases W with
    | nil => exact absurd rfl hv
    | @cons _ u _ h W' =>
      refine ⟨u, h, ?_⟩
      have := T.dist_le W'
      rw [SimpleGraph.Walk.length_cons] at hW
      omega
  choose! q hq1 hq2 using h1
  let f : {v // v ≠ a} → T.edgeSet := fun v => ⟨s(v.1, q v.1), hq1 v.1 v.2⟩
  have finj : Function.Injective f := by
    intro u v h
    have h' : s(u.1, q u.1) = s(v.1, q v.1) := congrArg Subtype.val h
    rw [Sym2.eq_iff] at h'
    rcases h' with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact Subtype.ext h1
    · have a1 := hq2 u.1 u.2
      have a2 := hq2 v.1 v.2
      rw [h2] at a1
      rw [← h1] at a2
      omega
  have hc : Nat.card T.edgeSet ≤ Nat.card {v // v ≠ a} := by
    have e1 := hT.card_edgeFinset
    have e2 : Fintype.card {v // v ≠ a} = Fintype.card β - 1 := by
      rw [Fintype.card_subtype_compl (fun v => v = a)]; simp
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, e2, ← SimpleGraph.edgeFinset_card]
    omega
  obtain ⟨-, fs⟩ := finj.bijective_of_nat_card_le hc
  refine ⟨q, fun x y hxy => ?_⟩
  obtain ⟨v, hv⟩ := fs ⟨s(x, y), hxy⟩
  have h' : s(v.1, q v.1) = s(x, y) := congrArg Subtype.val hv
  rw [Sym2.eq_iff] at h'
  rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; rw [← h1]; exact ⟨v.2, h2⟩
  · right; rw [← h1]; exact ⟨v.2, h2⟩

/-- A connected graph with at most as many edges as vertices has a pointer map. -/
theorem connected_pointer {β : Type} [Finite β] {H : SimpleGraph β} (hH : H.Connected)
    (hc : Nat.card H.edgeSet ≤ Nat.card β) :
    ∃ p : β → β, ∀ x y, H.Adj x y → p x = y ∨ p y = x := by
  classical
  cases nonempty_fintype β
  obtain ⟨T, hle, hT⟩ := hH.exists_isTree_le
  have hsub : T.edgeSet ⊆ H.edgeSet := SimpleGraph.edgeSet_mono hle
  have hab : ∃ a b, ∀ x y, H.Adj x y → T.Adj x y ∨ s(x, y) = s(a, b) := by
    by_cases hE : H.edgeSet ⊆ T.edgeSet
    · obtain ⟨a⟩ := hH.nonempty
      exact ⟨a, a, fun x y h => .inl (hE (show s(x, y) ∈ H.edgeSet from h))⟩
    · obtain ⟨e, he, he'⟩ := Set.not_subset.1 hE
      have h1 : (H.edgeSet \ T.edgeSet).ncard ≤ 1 := by
        have e1 := hT.card_edgeFinset
        have e2 : T.edgeSet.ncard = T.edgeFinset.card := by
          rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
        have e3 := Set.ncard_sdiff_add_ncard_of_subset hsub
        have e4 : H.edgeSet.ncard ≤ Fintype.card β := by
          rw [← Nat.card_eq_fintype_card]; exact hc
        omega
      induction e using Sym2.ind with
      | _ a b =>
        refine ⟨a, b, fun x y h => ?_⟩
        by_cases ht : T.Adj x y
        · exact .inl ht
        · exact .inr ((Set.ncard_le_one_iff (Set.toFinite _)).1 h1 ⟨h, ht⟩ ⟨he, he'⟩)
  obtain ⟨a, b, hab⟩ := hab
  obtain ⟨q, hq⟩ := tree_pointer hT a
  refine ⟨fun x => if x = a then b else q x, fun x y h => ?_⟩
  rcases hab x y h with h | h
  · rcases hq x y h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; simp [h1, h2]
    · right; simp [h1, h2]
  · rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; simp [h1, h2]
    · right; simp [h1, h2]

/-- **At most one loop in each component = each edge can be charged to one of its ends.** -/
theorem atMostOneLoop_iff {α : Type} [Finite α] (G : SimpleGraph α) :
    AtMostOneLoop G ↔ ∃ p : α → α, ∀ x y, G.Adj x y → p x = y ∨ p y = x := by
  classical
  constructor
  · intro h
    have h1 : ∀ C : G.ConnectedComponent, ∃ p : α → α,
        ∀ x y, x ∈ C → y ∈ C → G.Adj x y → p x = y ∨ p y = x := by
      intro C
      obtain ⟨p, hp⟩ := connected_pointer C.connected_toSimpleGraph (h C)
      refine ⟨fun x => if hx : x ∈ C then (p ⟨x, hx⟩).1 else x, fun x y hx hy hxy => ?_⟩
      rcases hp ⟨x, hx⟩ ⟨y, hy⟩ ((C.toSimpleGraph_adj hx hy).2 hxy) with h | h
      · left; simp [hx, h]
      · right; simp [hy, h]
    choose P hP using h1
    refine ⟨fun x => P (G.connectedComponentMk x) x, fun x y hxy => ?_⟩
    have e : G.connectedComponentMk x = G.connectedComponentMk y :=
      SimpleGraph.ConnectedComponent.sound hxy.reachable
    have := hP (G.connectedComponentMk x) x y rfl e.symm hxy
    simpa [e] using this
  · rintro ⟨p, hp⟩ C
    have h1 : ∀ e : C.toSimpleGraph.edgeSet, ∃ v : C, ∃ u : C, e.1 = s(v, u) ∧ p v.1 = u.1 := by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : G.Adj x.1 y.1 := (C.toSimpleGraph_adj x.2 y.2).1 he
        rcases hp _ _ hxy with h | h
        · exact ⟨x, y, rfl, h⟩
        · exact ⟨y, x, Sym2.eq_swap, h⟩
    choose f g hf hg using h1
    refine Nat.card_le_card_of_injective f fun e₁ e₂ h => ?_
    have h2 : g e₁ = g e₂ := Subtype.ext (by rw [← hg, ← hg, h])
    exact Subtype.ext (by rw [hf, hf, h, h2])

/-- Follow the pointers until an exit vertex `u` is met and take its label `C u`; vertices that
never meet an exit get `c₀`. The label of `v` is that of `p v`, unless `v` is an exit. -/
theorem labels {α β : Type} (p : α → α) (ex : α → Prop) (T : β → Prop) (C : α → β) (c₀ : β)
    (hC : ∀ v, ex v → T (C v)) (h₀ : T c₀) :
    ∃ L : α → β, (∀ v, T (L v)) ∧ (∀ v, ex v → L v = C v) ∧ ∀ v, ¬ ex v → L v = L (p v) := by
  classical
  let L : α → β := fun v => if h : ∃ k, ex (p^[k] v) then C (p^[Nat.find h] v) else c₀
  refine ⟨L, fun v => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · by_cases h : ∃ k, ex (p^[k] v)
    · simp only [L, dif_pos h]; exact hC _ (Nat.find_spec h)
    · simp only [L, dif_neg h]; exact h₀
  · have h : ∃ k, ex (p^[k] v) := ⟨0, hv⟩
    have e : Nat.find h = 0 := (Nat.find_eq_zero h).2 hv
    simp only [L, dif_pos h, e, Function.iterate_zero, id]
  · by_cases h : ∃ k, ex (p^[k] v)
    · have h' : ∃ k, ex (p^[k + 1] v) := by
        obtain ⟨k, hk⟩ := h
        cases k with
        | zero => exact absurd hk hv
        | succ k => exact ⟨k, hk⟩
      have h'' : ∃ k, ex (p^[k] (p v)) := h'
      have e : Nat.find h = Nat.find h'' + 1 := Nat.find_comp_succ h h' hv
      simp only [L, dif_pos h, dif_pos h'', e, Function.iterate_succ, Function.comp]
    · have h'' : ¬ ∃ k, ex (p^[k] (p v)) := fun ⟨k, hk⟩ => h ⟨k + 1, hk⟩
      simp only [L, dif_neg h, dif_neg h'']

end QGW
