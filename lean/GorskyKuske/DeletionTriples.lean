import GorskyKuske.FullResolution

/-!
# Three-terminal cyclability after vertex deletion

This module proves the three-terminal case of Dirac's theorem for arbitrary color
patterns, and the elementary obstruction where three degree-two survivors share
a neighbor. Neither proof uses a graph-theoretic axiom.
-/

namespace GorskyKuske

open Classical

theorem cardV_three_distinct {n : Nat} {u v w : V n}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    cardV n (fun x => x = u ∨ x = v ∨ x = w) = 3 := by
  have hpair := cardV_union_disjoint (P := fun x => x = v) (Q := fun x => x = w)
    (fun _ ⟨h₁, h₂⟩ => hvw (h₁.symm.trans h₂))
  have hthree := cardV_union_disjoint (P := fun x => x = u) (Q := fun x => x = v ∨ x = w)
    (fun _ ⟨h₁, h₂⟩ => h₂.elim (fun h => huv (h₁.symm.trans h)) (fun h => huw (h₁.symm.trans h)))
  rw [cardV_singleton, cardV_singleton] at hpair
  rw [cardV_singleton, hpair] at hthree
  exact hthree

namespace BipGraph

variable {n : Nat}

/-- Every triple avoiding the deleted vertex lies on a common cycle avoiding it. -/
def ThreeCyclableAfter (G : BipGraph n) (v : V n) : Prop :=
  ∀ Q : V n → Prop, (∀ z, Q z → z ≠ v) → cardV n Q = 3 →
    ∃ C : G.SimpleCycle, (∀ z ∈ C.verts, z ≠ v) ∧ ∀ z, Q z → z ∈ C.verts

/-- Every neighbor of the root has degree three and sees a single common second vertex. -/
def HasDegreeThreeObstruction (G : BipGraph n) (v : V n) : Prop :=
  ∃ s : V n, s ≠ v ∧ ∀ y, G.adj v y → G.deg y = 3 ∧ G.adj s y

/-- Order three terminals so that the first two have no edge between them. -/
private theorem order_triple (G : BipGraph n) {Q : V n → Prop} (hQ : cardV n Q = 3) :
    ∃ a b w, Q a ∧ Q b ∧ Q w ∧ a ≠ b ∧ ¬ G.adj a b ∧
      ∀ t, Q t → t = a ∨ t = b ∨ t = w := by
  let qs := listOfPred (allV n) Q
  have hlen : qs.length = 3 := by rw [show qs.length = cardV n Q from length_listOfPred _ _]; exact hQ
  have hnd : qs.Nodup := nodup_listOfPred (nodup_allV n) Q
  have hm : ∀ t, t ∈ qs ↔ Q t := fun t => by
    dsimp only [qs]; rw [mem_listOfPred]; exact ⟨fun h => h.2, fun h => ⟨mem_allV t, h⟩⟩
  let x := qs[0]'(by omega)
  let y := qs[1]'(by omega)
  let z := qs[2]'(by omega)
  have hx : Q x := (hm _).mp (List.getElem_mem _)
  have hy : Q y := (hm _).mp (List.getElem_mem _)
  have hz : Q z := (hm _).mp (List.getElem_mem _)
  have hxy : x ≠ y := fun h => by have := nodup_getElem_inj' hnd (i := 0) (j := 1) (by omega) (by omega) h; omega
  have hxz : x ≠ z := fun h => by have := nodup_getElem_inj' hnd (i := 0) (j := 2) (by omega) (by omega) h; omega
  have hyz : y ≠ z := fun h => by have := nodup_getElem_inj' hnd (i := 1) (j := 2) (by omega) (by omega) h; omega
  have hall (t) (ht : Q t) : t = x ∨ t = y ∨ t = z := by
    rcases List.mem_iff_getElem.mp ((hm t).mpr ht) with ⟨i, hi, rfl⟩
    have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases h with rfl | rfl | rfl <;> simp [x,y,z]
  have hn : ¬ G.adj x y ∨ ¬ G.adj x z ∨ ¬ G.adj y z := by
    cases x <;> cases y <;> cases z <;> simp [adj]
  rcases hn with h | h | h
  · exact ⟨x,y,z,hx,hy,hz,hxy,h,hall⟩
  · refine ⟨x,z,y,hx,hz,hy,hxz,h,?_⟩
    intro t ht; rcases hall t ht with e | e | e <;> simp [e]
  · refine ⟨y,z,x,hy,hz,hx,hyz,h,?_⟩
    intro t ht; rcases hall t ht with e | e | e <;> simp [e]

private theorem induced_nonadjacent_pair_cycle (G : BipGraph n) {U : V n → Prop} {a b : V n}
    (ha : U a) (hb : U b) (hab : a ≠ b) (hnab : ¬ G.adj a b)
    (hcut : ∀ S : V n → Prop, G.IsVertexCutIn U S → 2 ≤ cardV n S) :
    ∃ C : (subSGraph G U).SimpleCycle, encodeV n a ∈ C.verts ∧ encodeV n b ∈ C.verts := by
  let H := subSGraph G U
  have hreach (S : V n → Prop) (hS : cardV n S < 2) (haS : ¬ S a) (hbS : ¬ S b) :
      G.ReachIn (fun z => U z ∧ ¬ S z) a b := by
    exact Classical.byContradiction fun h => (Nat.not_le_of_lt hS)
      (hcut S ⟨a,b,ha,haS,hb,hbS,h⟩)
  apply H.menger_two_paths_of_nonadj (fun h => hab (encodeV_inj n h))
  · rw [subSGraph_adj_encodeV]; exact fun h => hnab h.2.2
  · have hr := hreach (fun _ => False) (by rw [cardV_false]; decide) id id
    exact H.reachIn_mono (fun _ _ => trivial) (reachIn_lift_subSGraph G U _ hr)
  · intro i hia hib
    let t := decodeV n i
    have hi : i = encodeV n t := (encodeV_decodeV n i).symm
    have hr := hreach (fun z => z = t) (by rw [cardV_singleton]; decide)
      (fun e => hia (hi.trans (congrArg (encodeV n) e.symm)))
      (fun e => hib (hi.trans (congrArg (encodeV n) e.symm)))
    apply H.reachIn_mono _ (reachIn_lift_subSGraph G U _ hr)
    intro j hj hji; subst j; exact hj rfl


/-- A separator between a source and a sufficiently long cycle induces a vertex cut. -/
theorem induced_cycle_fan_bound (G : BipGraph n) {U : V n → Prop} {k : Nat}
    (hcut : ∀ S : V n → Prop, G.IsVertexCutIn U S → k ≤ cardV n S)
    {w : V n} (hw : U w) (C : (subSGraph G U).SimpleCycle) (hL : k ≤ C.verts.length)
    (X : Fin (2*n) → Prop) (hnX : ¬ X (encodeV n w))
    (hX : ∀ c, c ∈ C.verts → ¬ X c →
      ¬ (subSGraph G U).ReachIn (fun i => ¬ X i) (encodeV n w) c) :
    k ≤ cardFin (2*n) X := by
  let H := subSGraph G U
  apply Classical.byContradiction; intro hlt
  obtain ⟨c, hc, hnc⟩ : ∃ c, c ∈ C.verts ∧ ¬ X c := by
    apply Classical.byContradiction; intro hnone
    have hle : C.verts.length ≤ cardFin (2*n) X := by
      rw [← listCard_true C.verts]
      apply listCard_le_of_inj C.nodup (fun x => x) (fun _ => True) X
      · intro j hj _; exact ⟨List.mem_finRange _, Classical.byContradiction fun hn => hnone ⟨j,hj,hn⟩⟩
      · intro _ _ _ _ _ _ h; exact h
    omega
  let S : V n → Prop := fun z => X (encodeV n z)
  have hsize : cardV n S = cardFin (2*n) X := by
    rw [← cardFin_encodeV n S]; exact cardFin_congr (fun i => by simp [S,encodeV_decodeV])
  let t := decodeV n c
  have hc' : encodeV n t = c := encodeV_decodeV n c
  rcases simpleCycle_of_subSGraph G U C with ⟨C',hU,hmem⟩
  have ht : U t := hU _ ((hmem t).mpr (hc' ▸ hc))
  apply hlt; rw [← hsize]; apply hcut
  refine ⟨w,t,hw,hnX,ht,(fun h => hnc (hc' ▸ h)),?_⟩
  intro hr; apply hX c hc hnc; rw [← hc']
  apply H.reachIn_mono _ (reachIn_lift_subSGraph G U (fun z => ¬ S z) hr)
  intro j hj; simpa [S,encodeV_decodeV] using hj


/-- A 2-connected induced bipartite graph containing three distinct vertices has a
cycle through any specified two of them. A 2-fan handles an adjacent specified pair. -/
theorem induced_pair_cycle (G : BipGraph n) {U : V n → Prop} {a b c : V n}
    (ha : U a) (hb : U b) (hc : U c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcut : ∀ S : V n → Prop, G.IsVertexCutIn U S → 2 ≤ cardV n S) :
    ∃ C : (subSGraph G U).SimpleCycle, encodeV n a ∈ C.verts ∧ encodeV n b ∈ C.verts := by
  let H := subSGraph G U
  have insert (C : H.SimpleCycle) (u w : V n) (hu : encodeV n u ∈ C.verts) (hw : U w) :
      ∃ D : H.SimpleCycle, encodeV n u ∈ D.verts ∧ encodeV n w ∈ D.verts := by
    by_cases hm : encodeV n w ∈ C.verts
    · exact ⟨C, hu, hm⟩
    have hlen : 2 ≤ C.verts.length := by have := C.len_ge; omega
    rcases H.menger_fan (encodeV n w) (fun i => i ∈ C.verts) hm 2
        (G.induced_cycle_fan_bound hcut hw C hlen) with ⟨ps, hps, hdis⟩
    let P : Fin (2*n) → Prop := fun i => i = encodeV n u
    rcases H.fan_reroute_cycle C P (fun _ h => h ▸ hu) 1 (by decide)
        (cardFin_singleton _) (encodeV n w) hm ps hps hdis with ⟨D, hwD, hD⟩
    exact ⟨D, hD _ rfl, hwD⟩
  have noTriangle : ¬ G.adj a b ∨ ¬ G.adj a c ∨ ¬ G.adj b c := by
    cases a <;> cases b <;> cases c <;> simp [adj]
  rcases noTriangle with h | h | h
  · exact G.induced_nonadjacent_pair_cycle ha hb hab h hcut
  · rcases G.induced_nonadjacent_pair_cycle ha hc hac h hcut with ⟨C, haC, _⟩
    exact insert C a b haC hb
  · rcases G.induced_nonadjacent_pair_cycle hb hc hbc h hcut with ⟨C, hbC, _⟩
    rcases insert C b a hbC ha with ⟨D, hbD, haD⟩
    exact ⟨D, haD, hbD⟩

/-- Dirac cyclability for three arbitrary vertices in an induced 3-connected graph.
Two nonadjacent terminals sit on a cycle by Menger. A 3-fan inserts the last one. -/
theorem dirac_three_vertices_cycle (G : BipGraph n) {U Q : V n → Prop}
    (hQU : ∀ z, Q z → U z) (hQ : cardV n Q = 3)
    (hcut : ∀ S : V n → Prop, G.IsVertexCutIn U S → 3 ≤ cardV n S) :
    ∃ C : G.SimpleCycle, (∀ z ∈ C.verts, U z) ∧ ∀ z, Q z → z ∈ C.verts := by
  rcases G.order_triple hQ with ⟨a,b,w,ha,hb,hw,hab,hnab,hall⟩
  let H := subSGraph G U
  obtain ⟨C, haC, hbC⟩ := G.induced_nonadjacent_pair_cycle (hQU _ ha) (hQU _ hb) hab hnab
    (fun S h => Nat.le_trans (by decide : 2 ≤ 3) (hcut S h))
  have finish (D : H.SimpleCycle) (haD : encodeV n a ∈ D.verts)
      (hbD : encodeV n b ∈ D.verts) (hwD : encodeV n w ∈ D.verts) :
      ∃ C : G.SimpleCycle, (∀ z ∈ C.verts, U z) ∧ ∀ z, Q z → z ∈ C.verts := by
    rcases simpleCycle_of_subSGraph G U D with ⟨C', hU, hmem⟩
    refine ⟨C',hU,?_⟩
    intro t ht; apply (hmem t).mpr
    rcases hall t ht with rfl | rfl | rfl <;> assumption
  by_cases hwC : encodeV n w ∈ C.verts
  · exact finish C haC hbC hwC
  have hsep := G.induced_cycle_fan_bound hcut (hQU _ hw) C C.len_ge
  rcases H.menger_fan (encodeV n w) (fun i => i ∈ C.verts) hwC 3 hsep with ⟨Ps,hPs,hdis⟩
  let P : Fin (2*n) → Prop := fun i => i = encodeV n a ∨ i = encodeV n b
  have hP (i) (h : P i) : i ∈ C.verts := h.elim (fun e => e ▸ haC) (fun e => e ▸ hbC)
  have hPc : cardFin (2*n) P = 2 := by
    have hp := cardFin_union_disjoint (P := fun i => i = encodeV n a) (Q := fun i => i = encodeV n b)
      (fun _ ⟨e₁,e₂⟩ => hab (encodeV_inj n (e₁.symm.trans e₂)))
    simpa [P,cardFin_singleton] using hp
  rcases H.fan_reroute_cycle C P hP 2 (by decide) hPc (encodeV n w) hwC Ps hPs hdis with ⟨D,hwD,hPD⟩
  exact finish D (hPD _ (Or.inl rfl)) (hPD _ (Or.inr rfl)) hwD

/-- Consecutive vertices in either orientation, including the closing edge. -/
private def cycleIncident {G : BipGraph n} (C : G.SimpleCycle) (u w : V n) : Prop :=
  ∃ i : Fin C.verts.length,
    let a := C.verts[i.1]'i.2
    let b := C.verts[(i.1 + 1) % C.verts.length]'(Nat.mod_lt _ (by have := C.len_ge; omega))
    (a = u ∧ b = w) ∨ (a = w ∧ b = u)

private theorem cycleIncident_symm {G : BipGraph n} {C : G.SimpleCycle} {x y : V n}
    (h : cycleIncident C x y) : cycleIncident C y x := by
  rcases h with ⟨i, h | h⟩
  · exact ⟨i, Or.inr h⟩
  · exact ⟨i, Or.inl h⟩

private theorem cycleIncident_spec {G : BipGraph n} {C : G.SimpleCycle} {x y : V n}
    (h : cycleIncident C x y) : G.adj x y ∧ y ∈ C.verts := by
  rcases h with ⟨i, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact ⟨C.edges i, List.getElem_mem _⟩
  · exact ⟨G.adj_symm (C.edges i), List.getElem_mem _⟩

private theorem cycleIncident_pair {G : BipGraph n} (C : G.SimpleCycle)
    {u : V n} (hu : u ∈ C.verts) :
    ∃ p q, p ≠ q ∧ ∀ z, cycleIncident C u z ↔ z = p ∨ z = q := by
  let L := C.verts.length
  have hL : 3 ≤ L := C.len_ge
  let vertex (i : Fin L) := C.verts[i.1]'i.2
  let next (i : Fin L) : Fin L := ⟨(i.1+1) % L, Nat.mod_lt _ (by omega)⟩
  have hvertex {i j : Fin L} (e : vertex i = vertex j) : i = j :=
    Fin.ext (nodup_getElem_inj' C.nodup i.2 j.2 e)
  have hnext {i j : Fin L} (e : next i = next j) : i = j := by
    have he := congrArg Fin.val e; dsimp only [next] at he
    by_cases hi : i.1 + 1 < L <;> by_cases hj : j.1 + 1 < L
    · rw [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at he; exact Fin.ext (by omega)
    · rw [Nat.mod_eq_of_lt hi, show j.1 + 1 = L by omega, Nat.mod_self] at he; omega
    · rw [show i.1 + 1 = L by omega, Nat.mod_self,Nat.mod_eq_of_lt hj] at he; omega
    · exact Fin.ext (by omega)
  rcases List.mem_iff_getElem.mp hu with ⟨k,hk,hku⟩
  let i : Fin L := ⟨k,hk⟩
  have hi : vertex i = u := hku
  let prev : Fin L := ⟨if k = 0 then L - 1 else k - 1, by dsimp only [L] at *; split <;> omega⟩
  have hpre : next prev = i := by
    apply Fin.ext; change ((if k = 0 then L - 1 else k - 1) + 1) % L = k
    by_cases h : k = 0
    · rw [ite_eq_left h, show L - 1 + 1 = L by omega, Nat.mod_self,h]
    · rw [ite_eq_right h, show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt hk]
  have hneq : prev ≠ next i := by
    intro e
    have h := congrArg Fin.val e
    change (if k = 0 then L - 1 else k - 1) = (k + 1) % L at h
    have hkL : k < L := hk
    by_cases hz : k = 0
    · rw [ite_eq_left hz, Nat.mod_eq_of_lt (by omega)] at h; omega
    · rw [ite_eq_right hz] at h
      by_cases hl : k + 1 < L
      · rw [Nat.mod_eq_of_lt hl] at h; omega
      · rw [show k+1 = L by omega, Nat.mod_self] at h; omega
  refine ⟨vertex prev,vertex (next i),fun e => hneq (hvertex e),?_⟩
  intro z; change (∃ j, (vertex j = u ∧ vertex (next j) = z) ∨
    (vertex j = z ∧ vertex (next j) = u)) ↔ _
  constructor
  · rintro ⟨j,h | h⟩
    · have e := hvertex (h.1.trans hi.symm); subst j; exact Or.inr h.2.symm
    · have e := hnext ((hvertex (h.2.trans hi.symm)).trans hpre.symm)
      subst j; exact Or.inl h.1.symm
  · rintro (rfl | rfl)
    · exact ⟨prev,Or.inr ⟨rfl,hpre ▸ hi⟩⟩
    · exact ⟨i,Or.inl ⟨hi,rfl⟩⟩

/-- The three degree-two survivors would require three distinct cycle edges at their
common neighbor. This direction uses only the definition of a simple cycle. -/
theorem degree_three_obstruction_forbids_neighbor_cycle (G : BipGraph n) {v : V n}
    (hv : G.deg v = 3) (hbad : G.HasDegreeThreeObstruction v) (C : G.SimpleCycle)
    (havoid : ∀ z ∈ C.verts, z ≠ v) : ¬ ∀ y, G.adj v y → y ∈ C.verts := by
  intro hall
  rcases hbad with ⟨s,hsv,hbad⟩
  have forced (y) (hy : G.adj v y) : cycleIncident C y s := by
    rcases cycleIncident_pair C (hall y hy) with ⟨p,q,hpq,hpair⟩
    have hP := cycleIncident_spec ((hpair p).mpr (Or.inl rfl))
    have hQ := cycleIncident_spec ((hpair q).mpr (Or.inr rfl))
    apply (hpair s).mpr
    apply Classical.byContradiction; intro hn
    have hsub (z : V n) (hz : z = v ∨ z = p ∨ z = q) : G.adj y z := by
      rcases hz with rfl | rfl | rfl
      · exact G.adj_symm hy
      · exact hP.1
      · exact hQ.1
    have hstrict := cardV_strict_mono hsub
      ⟨s, fun h => h.elim hsv hn, G.adj_symm (hbad y hy).2⟩
    rw [cardV_three_distinct (havoid p hP.2).symm (havoid q hQ.2).symm hpq] at hstrict
    change 3 < G.deg y at hstrict
    exact (Nat.not_lt_of_ge (Nat.le_of_eq (hbad y hy).1)) hstrict
  have hdeg : cardV n (fun z => G.adj v z) = 3 := hv
  rcases cardV_pos_iff.mp (by omega : 0 < cardV n (fun z => G.adj v z)) with ⟨y,hy⟩
  rcases cycleIncident_pair C (cycleIncident_spec (forced y hy)).2 with ⟨p,q,hpq,hpair⟩
  have hsub := cardV_mono (P := fun z => G.adj v z) (Q := fun z => z = p ∨ z = q)
    (fun z hz => (hpair z).mp (cycleIncident_symm (forced z hz)))
  have hsize := cardV_union_disjoint (P := fun z => z = p) (Q := fun z => z = q)
    (fun _ ⟨a,b⟩ => hpq (a.symm.trans b))
  rw [cardV_singleton,cardV_singleton] at hsize
  omega

end BipGraph
end GorskyKuske
