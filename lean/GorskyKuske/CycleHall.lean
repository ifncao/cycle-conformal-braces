import GorskyKuske.PathExtension

/-! Hall's theorem for balanced induced subgraphs and an exact cut test for a single cycle. -/

namespace GorskyKuske.BipGraph

open Classical
variable {n : Nat} {G : BipGraph n}

private theorem first_edge_of_path (R : V n → Prop) (a b : Fin n)
    {p : List (Fin (2 * n))}
    (hp : (subSGraph G R).IsSimplePath p (encodeV n (.inl a)) (encodeV n (.inr b))) :
    ∃ y : Fin n, R (.inr y) ∧ G.adjAB a y ∧ encodeV n (.inr y) ∈ p := by
  cases p with
  | nil => exact False.elim (hp.1 rfl)
  | cons u tail =>
    have hu : u = encodeV n (.inl a) := Option.some.inj hp.2.2.1
    subst u
    cases tail with
    | nil =>
      have e := encodeV_inj n (Option.some.inj hp.2.2.2.1)
      exact False.elim (Sum.inl_ne_inr e)
    | cons w ws =>
      have edge := hp.2.2.2.2.1
      have h := edge.2.2
      rw [decodeV_encodeV] at h
      cases hw : decodeV n w with
      | inl a' => rw [hw] at h; exact False.elim h
      | inr y =>
        rw [hw] at h
        refine ⟨y, hw ▸ edge.2.1, h, ?_⟩
        rw [← hw, encodeV_decodeV]
        simp

/-- Sufficiency in Hall's marriage theorem, with both shores restricted by `R`.
Use set Menger on the entire two shores. Each disjoint path supplies its first edge. -/
theorem perfectMatchingOut_of_hall (R : V n → Prop)
    (hbal : cardFin n (fun a => R (.inl a)) = cardFin n (fun b => R (.inr b)))
    (hall : ∀ S : Fin n → Prop, (∀ a, S a → R (.inl a)) →
      cardFin n S ≤ cardFin n (fun b => R (.inr b) ∧ ∃ a, S a ∧ G.adjAB a b)) :
    G.HasPerfectMatchingOut R := by
  classical
  let k := cardFin n (fun a => R (.inl a))
  let H := subSGraph G R
  let A := fun i => ∃ a : Fin n, R (.inl a) ∧ i = encodeV n (.inl a)
  let B := fun i => ∃ b : Fin n, R (.inr b) ∧ i = encodeV n (.inr b)
  have sep : ∀ Z, H.IsABSeparator A B Z → k ≤ cardFin (2*n) Z := by
    intro Z hZ
    let left := fun a : Fin n => Z (encodeV n (.inl a))
    let right := fun b : Fin n => Z (encodeV n (.inr b))
    let S := fun a : Fin n => R (.inl a) ∧ ¬ left a
    have count := cardFin_encodeV n (fun v => Z (encodeV n v))
    simp only [encodeV_decodeV, cardV_eq_add] at count
    have cover : cardFin n S ≤ cardFin n right :=
      Nat.le_trans (hall S (fun _ h => h.1)) (cardFin_mono (by
        rintro b ⟨hb, a, ha, edge⟩
        exact Classical.byContradiction fun hnb =>
          hZ _ _ ⟨a, ha.1, rfl⟩ ⟨b, hb, rfl⟩ ha.2 hnb
            (.step (.refl ha.2) hnb ((subSGraph_adj_encodeV G R _ _).mpr ⟨ha.1, hb, edge⟩))))
    have split := cardFin_add_compl (fun a => R (.inl a)) left
    have used := cardFin_mono (Q := left) (fun a (ha : R (.inl a) ∧ left a) => ha.2)
    change k ≤ _
    change cardFin n (fun a => R (.inl a) ∧ left a) + cardFin n S = k at split
    change cardFin (2*n) Z = cardFin n left + cardFin n right at count
    omega
  obtain ⟨paths, ends, disjoint⟩ := H.menger A B k sep
  have edgeOn (i : Fin k) : ∃ e : Fin n × Fin n,
      R (.inl e.1) ∧ R (.inr e.2) ∧ G.adjAB e.1 e.2 ∧
      encodeV n (.inl e.1) ∈ paths i ∧ encodeV n (.inr e.2) ∈ paths i := by
    obtain ⟨_, _, ⟨a, ha, rfl⟩, ⟨b, _, rfl⟩, path⟩ := ends i
    obtain ⟨y, hy, edge, mem⟩ := first_edge_of_path R a b path
    exact ⟨(a,y), ha, hy, edge, mem_of_firstOpt_eq path.2.2.1, mem⟩
  let e (i : Fin k) := Classical.choose (edgeOn i)
  have spec (i : Fin k) := Classical.choose_spec (edgeOn i)
  have leftInj (i j : Fin k) (eq : (e i).1 = (e j).1) : i = j := by
    apply Classical.byContradiction
    intro ne
    exact disjoint i j ne _ ((spec i).2.2.2.1) (eq ▸ (spec j).2.2.2.1)
  have rightInj (i j : Fin k) (eq : (e i).2 = (e j).2) : i = j := by
    apply Classical.byContradiction
    intro ne
    exact disjoint i j ne _ ((spec i).2.2.2.2) (eq ▸ (spec j).2.2.2.2)
  have leftSurj := surj_of_inj_card_le (fun i => (e i).1) (fun a => R (.inl a))
    (fun i => (spec i).1) leftInj (Nat.le_refl k)
  have rightSurj := surj_of_inj_card_le (fun i => (e i).2) (fun b => R (.inr b))
    (fun i => (spec i).2.1) rightInj (Nat.le_of_eq hbal.symm)
  let mate (a : Fin n) := if h : R (.inl a) then (e (Classical.choose (leftSurj a h))).2 else a
  have mateEdge (i : Fin k) : mate (e i).1 = (e i).2 := by
    have hi : R (.inl (e i).1) := (spec i).1
    have hi' := leftInj _ i (Classical.choose_spec (leftSurj _ hi))
    simp [mate, hi, hi']
  refine ⟨⟨mate, ?_, ?_, ?_⟩⟩
  · intro a ha
    obtain ⟨i, rfl⟩ := leftSurj a ha
    rw [mateEdge]
    exact ⟨(spec i).2.1, (spec i).2.2.1⟩
  · intro a b ha hb eq
    obtain ⟨i, rfl⟩ := leftSurj a ha
    obtain ⟨j, rfl⟩ := leftSurj b hb
    rw [mateEdge, mateEdge] at eq
    rw [rightInj i j eq]
  · intro b hb
    obtain ⟨i, rfl⟩ := rightSurj b hb
    exact ⟨(e i).1, (spec i).1, mateEdge i⟩

/-- Hall's inequalities written in terms of how a fixed cycle crosses each neighbourhood cut. -/
theorem conformal_iff_cut_crossing_bounds (C : G.SimpleCycle) :
    G.HasPerfectMatchingOut (fun v => v ∉ C.verts) ↔
    ∀ S : Fin n → Prop,
      let T : Fin n → Prop := fun b => ∃ a, S a ∧ G.adjAB a b
      G.cycCross C (VInPart (fun _ => False) T) (VInPart (fun a => ¬ S a) (fun _ => False)) +
        2 * cardFin n S ≤ 2 * cardFin n T := by
  constructor
  · intro pm S
    exact G.cut_crossing_bound_of_conformal S C pm
  · intro bounds
    obtain ⟨sizeA, sizeB⟩ := C.residual_shore_sizes
    apply perfectMatchingOut_of_hall _ (sizeA.trans sizeB.symm)
    intro S residual
    let T := fun b => ∃ a, S a ∧ G.adjAB a b
    have bound := bounds S
    have count := G.theorem_6_6_cut_crossing_identity S C
    let cross := G.cycCross C (VInPart (fun _ => False) T)
      (VInPart (fun a => ¬ S a) (fun _ => False))
    change cross + 2 * cardFin n S ≤ 2 * cardFin n T at bound
    change 2 * cardFin n (fun b => T b ∧ (.inr b) ∈ C.verts) =
      2 * cardFin n (fun a => S a ∧ (.inl a) ∈ C.verts) + cross at count
    have zero := cardFin_eq_zero_iff.mpr
      (fun a (ha : S a ∧ (.inl a : V n) ∈ C.verts) => residual a ha.1 ha.2)
    have split := cardFin_add_compl T (fun b => (.inr b) ∈ C.verts)
    have rhs := cardFin_congr (fun b => And.comm (a := (.inr b : V n) ∉ C.verts) (b := T b))
    change cardFin n S ≤ cardFin n (fun b => (.inr b : V n) ∉ C.verts ∧ T b)
    omega

/-- Every balanced induced subgraph of a complete bipartite graph is matchable, including
the empty graph. -/
theorem perfectMatchingOut_of_complete (complete : G.IsCompleteBipartite) (R : V n → Prop)
    (balance : cardFin n (fun a => R (.inl a)) = cardFin n (fun b => R (.inr b))) :
    G.HasPerfectMatchingOut R := by
  apply perfectMatchingOut_of_hall _ balance
  intro S sub
  by_cases h : ∃ a, S a
  · obtain ⟨a, ha⟩ := h
    apply Nat.le_trans (cardFin_mono sub)
    rw [balance]
    exact cardFin_mono (fun b hb => ⟨hb, a, ha, complete a b⟩)
  · rw [cardFin_eq_zero_iff.mpr (fun a ha => h ⟨a, ha⟩)]
    exact Nat.zero_le _

theorem isCycleConformal_of_complete (complete : G.IsCompleteBipartite) : G.IsCycleConformal := by
  intro C
  obtain ⟨left, right⟩ := C.residual_shore_sizes
  exact perfectMatchingOut_of_complete complete _ (left.trans right.symm)

end GorskyKuske.BipGraph
