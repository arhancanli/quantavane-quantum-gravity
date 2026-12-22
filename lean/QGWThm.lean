import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.Compact
import QGWImprove

/-! # Theorem W: at most one loop in each component of the inside of a min cut -/

namespace QGW
open Finset QG

section
variable {P : Type} [DecidableEq P]

/-- **The graph `I`**, the inside of `K`: its vertices are those of `K` other than the vertices of
`A` and `B`; `x`, `y` are joined if they are different and the edge `xy` has positive weight. -/
def inside (N : Network P) (K : Finset N.V) (A B : P) :
    SimpleGraph {v : N.V // v ∈ K ∧ v ≠ N.term A ∧ v ≠ N.term B} where
  Adj x y := x ≠ y ∧ 0 < N.w x y
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [N.w_symm]; exact h.2⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

/-- The loop condition gives one pointer map on the vertices of `N`. -/
theorem pointer_of_loop (N : Network P) (K : Finset N.V) (A B : P)
    (h : AtMostOneLoop (inside N K A B)) : ∃ p : N.V → N.V, ∀ x y, x ∈ K → y ∈ K →
      x ≠ N.term A → x ≠ N.term B → y ≠ N.term A → y ≠ N.term B →
      x ≠ y → 0 < N.w x y → p x = y ∨ p y = x := by
  classical
  obtain ⟨p, hp⟩ := (atMostOneLoop_iff _).1 h
  refine ⟨fun v => if hv : v ∈ K ∧ v ≠ N.term A ∧ v ≠ N.term B then (p ⟨v, hv⟩).1 else v, ?_⟩
  intro x y hx hy hxa hxb hya hyb hne hw
  have := hp ⟨x, hx, hxa, hxb⟩ ⟨y, hy, hya, hyb⟩ ⟨fun e => hne (congrArg Subtype.val e), hw⟩
  rcases this with h | h
  · left; simp [hx, hxa, hxb, h]
  · right; simp [hy, hya, hyb, h]

/-- The weights `c` and the numbers `x ≤ I(A:B)/2` such that `c` realises `S - x b_AB`. -/
def Adm (N : Network P) (A B : P) (K : Finset N.V) : Set ((N.V → N.V → ℝ) × ℝ) :=
  {q | (∀ u v, q.1 u v = q.1 v u) ∧ (∀ u v, 0 ≤ q.1 u v) ∧ (∀ u v, q.1 u v ≤ N.w u v) ∧
    (∀ u v, ¬ (u ∈ K ∧ v ∈ K) → q.1 u v = N.w u v) ∧ 0 ≤ q.2 ∧ q.2 ≤ N.I A B / 2 ∧
    ∀ X, (N.cuts X).inf' (N.cuts_nonempty X) (cut q.1) = N.S X - if (A ∈ X ↔ B ∈ X) then 0 else q.2}

theorem adm_compact (N : Network P) (A B : P) (K : Finset N.V) : IsCompact (Adm N A B K) := by
  have hc : ∀ u v, Continuous fun q : (N.V → N.V → ℝ) × ℝ => q.1 u v := fun u v => by fun_prop
  have hcut : ∀ U : Finset N.V, Continuous fun q : (N.V → N.V → ℝ) × ℝ => cut q.1 U := fun U => by
    unfold cut
    exact continuous_finset_sum _ fun u _ => continuous_finset_sum _ fun v _ => hc u v
  have hS : ∀ X, Continuous fun q : (N.V → N.V → ℝ) × ℝ =>
      (N.cuts X).inf' (N.cuts_nonempty X) (cut q.1) := fun X =>
    Continuous.finset_inf'_apply (N.cuts_nonempty X) fun U _ => hcut U
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := ((fun _ _ => 0, 0) :
    (N.V → N.V → ℝ) × ℝ)) (b := (N.w, N.I A B / 2))) ?_ ?_
  · unfold Adm
    simp only [Set.setOf_and, Set.setOf_forall]
    refine IsClosed.inter (isClosed_iInter fun u => isClosed_iInter fun v =>
      isClosed_eq (hc u v) (hc v u)) <| IsClosed.inter (isClosed_iInter fun u =>
      isClosed_iInter fun v => isClosed_le continuous_const (hc u v)) <| IsClosed.inter
      (isClosed_iInter fun u => isClosed_iInter fun v => isClosed_le (hc u v) continuous_const) <|
      IsClosed.inter (isClosed_iInter fun u => isClosed_iInter fun v => isClosed_iInter fun _ =>
        isClosed_eq (hc u v) continuous_const) <| IsClosed.inter
      (isClosed_le continuous_const continuous_snd) <| IsClosed.inter
      (isClosed_le continuous_snd continuous_const) <| isClosed_iInter fun X =>
        isClosed_eq (hS X) (continuous_const.sub ?_)
    split_ifs
    · exact continuous_const
    · exact continuous_snd
  · rintro ⟨c, x⟩ ⟨-, h1, h2, -, h3, h4, -⟩
    exact ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩

/-- **Theorem W.** Let `N` be a finite weighted graph with parties `P`, `A ≠ B`, and let `K` be a min
cut for `{A, B}`. Suppose that every connected component of the inside of `K` has at most as many
edges as vertices. Then there are weights `w'` on the same vertices, at most those of `N` and equal
to them on every edge that is not inside `K`, such that for EVERY region `X` the new entropy is
`S(X) - I(A:B)/2` if `X` separates `A` from `B`, and `S(X)` if not. -/
theorem theoremW (N : Network P) (A B : P) (hAB : A ≠ B) (K : Finset N.V) (hK : N.IsCut {A, B} K)
    (hmin : cut N.w K = N.S {A, B}) (hloop : AtMostOneLoop (inside N K A B)) :
    ∃ (w' : N.V → N.V → ℝ) (hs : ∀ u v, w' u v = w' v u) (h0 : ∀ u v, 0 ≤ w' u v),
      (∀ u v, w' u v ≤ N.w u v) ∧ (∀ u v, ¬ (u ∈ K ∧ v ∈ K) → w' u v = N.w u v) ∧
      ∀ X : Finset P,
        (N.reweight w' hs h0).S X = N.S X - if (A ∈ X ↔ B ∈ X) then 0 else N.I A B / 2 := by
  classical
  obtain ⟨p, hp⟩ := pointer_of_loop N K A B hloop
  have hne : (Adm N A B K).Nonempty := ⟨(N.w, 0), N.w_symm, N.w_nonneg, fun _ _ => le_rfl,
    fun _ _ _ => rfl, le_rfl, by linarith [N.I_nonneg A B], fun X => by
      simp only [ite_self, sub_zero]; rfl⟩
  obtain ⟨⟨c, x⟩, ⟨hs, h0, hle, hoff, x0, xg, hS⟩, hmax⟩ :=
    (adm_compact N A B K).exists_isMaxOn hne continuous_snd.continuousOn
  simp only at hs h0 hle hoff x0 xg hS
  have hS' : ∀ X, (N.reweight c hs h0).S X = N.S X - if (A ∈ X ↔ B ∈ X) then 0 else x := hS
  -- mutual information after an extraction of `y`
  have hI : ∀ (M : Network P) (y : ℝ), (∀ X, M.S X = N.S X - if (A ∈ X ↔ B ∈ X) then 0 else y) →
      M.I A B = N.I A B - 2 * y := by
    intro M y h
    unfold Network.I
    rw [h, h, h]
    simp [hAB, hAB.symm]
    ring
  rcases xg.eq_or_lt with e | lt
  · refine ⟨c, hs, h0, hle, hoff, fun X => ?_⟩
    rw [hS' X, e]
  exfalso
  have cK : cut c K = cut N.w K := Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v hv =>
    hoff u v fun h => (Finset.mem_compl.1 hv) h.2
  obtain ⟨w', hs', h0', d, dpos, hle', hoff', hS''⟩ := improve (N.reweight c hs h0) A B hAB K hK
    (by
      have e : cut (N.reweight c hs h0).w K = cut N.w K := cK
      rw [hS', e, hmin]; simp) p
    (fun u v h1 h2 h3 h4 h5 h6 h7 h8 => hp u v h1 h2 h3 h4 h5 h6 h7 (lt_of_lt_of_le h8 (hle u v)))
    (by rw [hI _ x hS']; linarith)
  have hS3 : ∀ X, (N.reweight w' hs' h0').S X = N.S X - if (A ∈ X ↔ B ∈ X) then 0 else x + d := by
    intro X
    refine (hS'' X).trans ?_
    rw [hS' X]
    split_ifs <;> ring
  have mem : (w', x + d) ∈ Adm N A B K := by
    refine ⟨hs', h0', fun u v => (hle' u v).trans (hle u v), fun u v h => (hoff' u v h).trans
      (hoff u v h), by linarith, ?_, hS3⟩
    have := (N.reweight w' hs' h0').I_nonneg A B
    rw [hI _ (x + d) hS3] at this
    change x + d ≤ N.I A B / 2
    linarith
  have h9 : x + d ≤ x := hmax mem
  linarith

variable [Fintype P]

/-- Theorem W as an identity with the Bell pair: `S - (I(A:B)/2) b_AB` is realised by a graph. -/
theorem theoremW_bell (N : Network P) (A B : P) (hAB : A ≠ B) (K : Finset N.V)
    (hK : N.IsCut {A, B} K) (hmin : cut N.w K = N.S {A, B})
    (hloop : AtMostOneLoop (inside N K A B)) :
    ∃ N' : Network P, ∀ X, N'.S X = N.S X - N.I A B / 2 * (bell A B).S X := by
  obtain ⟨w', hs, h0, -, -, h⟩ := theoremW N A B hAB K hK hmin hloop
  refine ⟨N.reweight w' hs h0, fun X => ?_⟩
  rw [h X, bell_S hAB]
  split_ifs <;> ring

/-- Every valid inequality `e ≥ 0` can be strengthened on a graph with the loop condition:
`e(S) ≥ (I(A:B)/2) e(b_AB)`. -/
theorem valid_of_loop (e : Finset P → ℝ) (he : Valid e) (N : Network P) (A B : P) (hAB : A ≠ B)
    (K : Finset N.V) (hK : N.IsCut {A, B} K) (hmin : cut N.w K = N.S {A, B})
    (hloop : AtMostOneLoop (inside N K A B)) :
    0 ≤ QG.val e N - N.I A B / 2 * QG.val e (bell A B) := by
  obtain ⟨N', h⟩ := theoremW_bell N A B hAB K hK hmin hloop
  have h1 := he N'
  have h2 : QG.val e N' = QG.val e N - N.I A B / 2 * QG.val e (bell A B) := by
    unfold QG.val
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun X _ => by rw [h X]; ring
  linarith

/-- **Corollary of Theorem W.** Let `e ≥ 0` be a valid inequality that is positive on the Bell pair
`AB`, and `N` a graph with `I(A:B) > 0` on which `e` is an equality. Then for EVERY min cut `K` for
`{A, B}` some connected component of the inside of `K` has more edges than vertices, that is, at
least two loops. -/
theorem corollaryW (e : Finset P → ℝ) (he : Valid e) (A B : P) (hAB : A ≠ B)
    (hpos : 0 < QG.val e (bell A B)) (N : Network P) (hsat : QG.val e N = 0) (hI : 0 < N.I A B)
    (K : Finset N.V) (hK : N.IsCut {A, B} K) (hmin : cut N.w K = N.S {A, B}) :
    ∃ C : (inside N K A B).ConnectedComponent, Nat.card C < Nat.card C.toSimpleGraph.edgeSet := by
  by_contra hcon
  push Not at hcon
  have := valid_of_loop e he N A B hAB K hK hmin hcon
  rw [hsat] at this
  have := mul_pos (half_pos hI) hpos
  linarith
end

/-! ## Sanity checks -/
section sanity

/-- Theorem W applies to the graph `star` with `A = 0`, `B = 1`, `K = {0, 1, 3}` (its inside is one vertex) and
gives weights with `S'(0) = 1/2`, `S'(01) = S'(2) = 1`; it has `S(0) = 1`. -/
example : ∃ (w' : QG.star.V → QG.star.V → ℝ) (hs : ∀ u v, w' u v = w' v u) (h0 : ∀ u v, 0 ≤ w' u v),
    (∀ u v, w' u v ≤ QG.star.w u v) ∧ (QG.star.reweight w' hs h0).S {0} = 1 / 2 ∧
    (QG.star.reweight w' hs h0).S {2} = 1 ∧ (QG.star.reweight w' hs h0).S {0, 1} = 1 := by
  have h01 : QG.star.S {0, 1} = 1 := by
    have i := star_I
    unfold Network.I at i
    rw [star_S_single, star_S_single] at i; linarith
  let K : Finset (Fin 4) := {0, 1, 3}
  have hK : QG.star.IsCut {0, 1} K := by
    intro q; change Fin.castSucc q ∈ K ↔ _; fin_cases q <;> decide
  have hKS : cut QG.star.w K = QG.star.S {0, 1} := by
    rw [h01]; change cut starW K = 1; rw [starW_cut]; simp [K]
  have hl : AtMostOneLoop (inside QG.star K 0 1) := by
    refine (atMostOneLoop_iff _).2 ⟨id, fun x y h => absurd ?_ h.1⟩
    have key : ∀ v : Fin 4, v ∈ K → v ≠ 0 → v ≠ 1 → v = 3 := by decide
    exact Subtype.ext ((key x.1 x.2.1 x.2.2.1 x.2.2.2).trans (key y.1 y.2.1 y.2.2.1 y.2.2.2).symm)
  obtain ⟨w', hs, h0, h1, -, h⟩ := theoremW QG.star 0 1 (by decide) K hK hKS hl
  refine ⟨w', hs, h0, h1, ?_, ?_, ?_⟩
  · rw [h, star_S_single, star_I, if_neg (by decide)]; norm_num
  · rw [h, star_S_single, if_pos (by decide)]; norm_num
  · rw [h, h01, if_pos (by decide)]; norm_num

/-- The triangle (3 vertices, 3 edges) satisfies the loop condition. -/
example : AtMostOneLoop (⊤ : SimpleGraph (Fin 3)) :=
  (atMostOneLoop_iff _).2 ⟨![1, 2, 0], by decide⟩

/-- Two triangles with a common edge (4 vertices, 5 edges) do not. -/
example : ¬ AtMostOneLoop (SimpleGraph.fromRel fun x y : Fin 4 => ¬ (x = 0 ∧ y = 1) ∧ ¬ (x = 1 ∧ y = 0)) := by
  rw [atMostOneLoop_iff]
  rintro ⟨p, h⟩
  simp only [SimpleGraph.fromRel_adj] at h
  have a := h 0 2 (by decide)
  have b := h 0 3 (by decide)
  have c := h 1 2 (by decide)
  have d := h 1 3 (by decide)
  have e := h 2 3 (by decide)
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;> rcases d with d | d <;>
    rcases e with e | e <;> simp_all
end sanity
end QGW

#print axioms QGW.atMostOneLoop_iff
#print axioms QGW.inequality_star
#print axioms QGW.theoremW
#print axioms QGW.corollaryW
#print axioms QGW.theoremW_bell
#print axioms QGW.valid_of_loop
