/-
Copyright (c) 2026 Open Math Problems Contributors.
-/
import GorskyKuske.CutBounds

namespace GorskyKuske.BipGraph

open Classical

variable {n : Nat}

/-- Delete every edge between `X` and `Y` from the complete balanced bipartite graph. -/
def knMinusRectangle (X Y : Fin n → Prop) : BipGraph n where
  adjAB a b := ¬ (X a ∧ Y b)

private noncomputable def vertexList (P : Fin n → Prop) : List (Fin n) :=
  listOfPred (List.finRange n) P

@[simp] private theorem mem_vertexList {P : Fin n → Prop} {a : Fin n} :
    a ∈ vertexList P ↔ P a := by
  simp [vertexList, mem_listOfPred, List.mem_finRange]

@[simp] private theorem length_vertexList (P : Fin n → Prop) :
    (vertexList P).length = cardFin n P :=
  length_listOfPred _ _

private theorem nodup_vertexList (P : Fin n → Prop) : (vertexList P).Nodup :=
  nodup_listOfPred (List.nodup_finRange n) _

/-- Members of the retained set satisfying `P` come first. -/
private noncomputable def orderedShore (U P : Fin n → Prop) : List (Fin n) :=
  vertexList (fun x => U x ∧ P x) ++ vertexList (fun x => U x ∧ ¬ P x)

@[simp] private theorem mem_orderedShore {U P : Fin n → Prop} {a : Fin n} :
    a ∈ orderedShore U P ↔ U a := by
  simp only [orderedShore, List.mem_append, mem_vertexList]
  by_cases h : P a <;> simp [h]

@[simp] private theorem length_orderedShore (U P : Fin n → Prop) :
    (orderedShore U P).length = cardFin n U := by
  simpa [orderedShore] using cardFin_add_compl U P

private theorem nodup_orderedShore (U P : Fin n → Prop) : (orderedShore U P).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨nodup_vertexList _, nodup_vertexList _, ?_⟩
  intro a ha b hb hab
  exact (mem_vertexList.mp hb).2 (hab ▸ (mem_vertexList.mp ha).2)

private theorem orderedShore_get {U P : Fin n → Prop} {i : Nat}
    (hi : i < (orderedShore U P).length) :
    P ((orderedShore U P)[i]) ↔ i < cardFin n (fun a => U a ∧ P a) := by
  unfold orderedShore at hi ⊢
  let first := vertexList (fun a => U a ∧ P a)
  have hlen : first.length = cardFin n (fun a => U a ∧ P a) := length_vertexList _
  by_cases h : i < first.length
  · rw [List.getElem_append_left (as := vertexList _) h]
    exact ⟨fun _ => hlen ▸ h, fun _ => (mem_vertexList.mp (List.getElem_mem h)).2⟩
  · rw [List.getElem_append_right (as := vertexList _) (Nat.le_of_not_gt h)]
    have htotal : i < first.length + (vertexList (fun a => U a ∧ ¬ P a)).length := by
      simpa only [List.length_append] using hi
    have hk : i - first.length < (vertexList (fun a => U a ∧ ¬ P a)).length := by omega
    have hnP := (mem_vertexList.mp (List.getElem_mem hk)).2
    exact ⟨fun hp => (hnP hp).elim, fun hi' => (h (hlen.symm ▸ hi')).elim⟩

/-- Pair equal positions of two duplicate-free enumerations. -/
private theorem pm_of_lists (G : BipGraph n) (R : V n → Prop)
    (left right : List (Fin n)) (hl : left.length = right.length)
    (hlnd : left.Nodup) (hrnd : right.Nodup)
    (hlmem : ∀ a, a ∈ left ↔ R (.inl a)) (hrmem : ∀ b, b ∈ right ↔ R (.inr b))
    (hadj : ∀ i (hi : i < left.length), G.adjAB left[i] (right[i]'(hl ▸ hi))) :
    ∃ pm : G.PerfectMatchingOut R, ∀ i (hi : i < left.length),
      pm.mate left[i] = right[i]'(hl ▸ hi) := by
  classical
  let mate (a : Fin n) :=
    if h : left.idxOf a < left.length then right[left.idxOf a]'(hl ▸ h) else a
  have atIndex (i) (hi : i < left.length) : mate left[i] = right[i]'(hl ▸ hi) := by
    have h := List.idxOf_lt_length_iff.mpr (List.getElem_mem hi)
    have hidx : left.idxOf left[i] = i := hlnd.getElem_inj.mp (List.getElem_idxOf h)
    simp [mate, hidx, hi]
  refine ⟨{ mate := mate, adj := ?_, inj := ?_, surj := ?_ }, atIndex⟩
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((hlmem a).mpr ha)
    rw [atIndex i hi]
    exact ⟨(hrmem _).mp (List.getElem_mem _), hadj i hi⟩
  · intro a b ha hb heq
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((hlmem a).mpr ha)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((hlmem b).mpr hb)
    rw [atIndex i hi, atIndex j hj] at heq
    obtain rfl := hrnd.getElem_inj.mp heq
    rfl
  · intro b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((hrmem b).mpr hb)
    have hi' : i < left.length := hl.symm ▸ hi
    exact ⟨left[i], (hlmem _).mp (List.getElem_mem hi'), atIndex i hi'⟩

/-- Hall's condition for a balanced induced subgraph with one missing rectangle. -/
theorem kn_minus_rectangle_pm_iff (X Y : Fin n → Prop) (R : V n → Prop)
    (hbal : cardFin n (fun a => R (.inl a)) = cardFin n (fun b => R (.inr b))) :
    (knMinusRectangle X Y).HasPerfectMatchingOut R ↔
      cardFin n (fun a => R (.inl a) ∧ X a) + cardFin n (fun b => R (.inr b) ∧ Y b) ≤
        cardFin n (fun b => R (.inr b)) := by
  let UA := fun a => R (.inl a)
  let UB := fun b => R (.inr b)
  have splitB := cardFin_add_compl UB Y
  constructor
  · rintro ⟨pm⟩
    have hinj : cardFin n (fun a => UA a ∧ X a) ≤ cardFin n (fun b => UB b ∧ ¬ Y b) := by
      apply cardFin_le_of_inj pm.mate
      · rintro a ⟨ha, hx⟩
        obtain ⟨hb, he⟩ := pm.adj a ha
        exact ⟨hb, fun hy => he ⟨hx, hy⟩⟩
      · exact fun a ha b hb eq => pm.inj a b ha.1 hb.1 eq
    change cardFin n (fun a => UA a ∧ X a) + cardFin n (fun b => UB b ∧ Y b) ≤ cardFin n UB
    omega
  · intro bound
    change cardFin n (fun a => UA a ∧ X a) + cardFin n (fun b => UB b ∧ Y b) ≤ cardFin n UB at bound
    have hl : (orderedShore UA X).length = (orderedShore UB (fun b => ¬ Y b)).length := by
      simpa using hbal
    obtain ⟨pm, _⟩ := pm_of_lists (knMinusRectangle X Y) R _ _ hl
      (nodup_orderedShore _ _) (nodup_orderedShore _ _)
      (fun _ => mem_orderedShore) (fun _ => mem_orderedShore) (by
        intro i hi hbad
        have hA := (orderedShore_get hi).mp hbad.1
        have hB := (orderedShore_get (U := UB) (P := fun b => ¬ Y b) (hl ▸ hi)).mpr (by omega)
        exact hB hbad.2)
    exact ⟨pm⟩

/-- Every balanced residual with at least `|X|+|Y|` vertices per shore has a perfect matching. -/
theorem kn_minus_rectangle_pm_of_size (X Y : Fin n → Prop) (R : V n → Prop)
    (hbal : cardFin n (fun a => R (.inl a)) = cardFin n (fun b => R (.inr b)))
    (hsize : cardFin n X + cardFin n Y ≤ cardFin n (fun b => R (.inr b))) :
    (knMinusRectangle X Y).HasPerfectMatchingOut R := by
  apply (kn_minus_rectangle_pm_iff X Y R hbal).mpr
  exact Nat.le_trans (Nat.add_le_add (cardFin_mono fun _ h => h.2)
    (cardFin_mono fun _ h => h.2)) hsize

/-- A simple cycle deleting at most `n−|X|−|Y|` vertices from each shore is conformal. -/
theorem kn_minus_rectangle_short_cycle_conformal (X Y : Fin n → Prop)
    (C : (knMinusRectangle X Y).SimpleCycle)
    (h : C.verts.length + 2 * (cardFin n X + cardFin n Y) ≤ 2 * n) :
    (knMinusRectangle X Y).HasPerfectMatchingOut (fun v => v ∉ C.verts) := by
  obtain ⟨ha, hb⟩ := C.residual_shore_sizes
  apply kn_minus_rectangle_pm_of_size X Y _ (ha.trans hb.symm)
  omega

private theorem cardFin_mem_list {l : List (Fin n)} (hl : l.Nodup) :
    cardFin n (fun a => a ∈ l) = l.length := by
  rw [← length_vertexList]
  apply List.Perm.length_eq
  exact (List.perm_ext_iff_of_nodup (nodup_vertexList _) hl).mpr (fun _ => mem_vertexList)

/-- Adjoin a perfect matching outside the endpoints of a given matching. -/
private theorem extend_with_residual (G : BipGraph n) (M : List (Fin n × Fin n))
    (hM : G.IsMatchingIn (fun _ => True) (fun _ => True) M)
    (hres : G.HasPerfectMatchingOut (VInPart (fun a => a ∉ M.map Prod.fst)
      (fun b => b ∉ M.map Prod.snd))) :
    ∃ pm : G.PerfectMatchingOut (VInPart (fun _ => True) (fun _ => True)),
      ∀ e ∈ M, pm.mate e.1 = e.2 := by
  classical
  let L := M.map Prod.fst
  let B := M.map Prod.snd
  have hlen : L.length = B.length := by simp [L, B]
  obtain ⟨p, hp⟩ := pm_of_lists G (VInPart (fun a => a ∈ L) (fun b => b ∈ B))
    L B hlen hM.1 hM.2.1 (fun _ => Iff.rfl) (fun _ => Iff.rfl) (by
      intro i hi
      have him : i < M.length := by simpa [L] using hi
      simpa only [L, B, List.getElem_map] using (hM.2.2 _ (List.getElem_mem him)).2.2)
  obtain ⟨q⟩ := hres
  let mate (a : Fin n) := if a ∈ L then p.mate a else q.mate a
  refine ⟨{mate := mate, adj := ?_, inj := ?_, surj := ?_}, ?_⟩
  · intro a _
    refine ⟨trivial, ?_⟩
    by_cases ha : a ∈ L
    · simpa [mate, ha] using (p.adj a ha).2
    · simpa [mate, ha] using (q.adj a ha).2
  · intro a a' _ _ heq
    by_cases ha : a ∈ L <;> by_cases ha' : a' ∈ L <;> simp only [mate, ha, ha', ite_true, ite_false] at heq
    · exact p.inj _ _ ha ha' heq
    · exact False.elim ((q.adj _ ha').1 (heq ▸ (p.adj _ ha).1))
    · exact False.elim ((q.adj _ ha).1 (heq.symm ▸ (p.adj _ ha').1))
    · exact q.inj _ _ ha ha' heq
  · intro b _
    by_cases hb : b ∈ B
    · obtain ⟨a, ha, heq⟩ := p.surj b hb
      change a ∈ L at ha
      exact ⟨a, trivial, by simp [mate, ha, heq]⟩
    · obtain ⟨a, ha, heq⟩ := q.surj b hb
      change a ∉ L at ha
      exact ⟨a, trivial, by simp [mate, ha, heq]⟩
  · intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    have hl : i < L.length := by simpa [L] using hi
    have hA : M[i].1 ∈ L := List.mem_map_of_mem (f := Prod.fst) (List.getElem_mem hi)
    simpa only [mate, hA, ite_true, L, B, List.getElem_map] using hp i hl

/-- All matchings of size `d` extend when `d + |X| + |Y| ≤ n`. -/
theorem kn_minus_rectangle_m_extendable (X Y : Fin n → Prop) (d : Nat)
    (h : d + cardFin n X + cardFin n Y ≤ n) : (knMinusRectangle X Y).IsMExtendable d := by
  let G := knMinusRectangle X Y
  constructor
  · apply kn_minus_rectangle_pm_of_size X Y
    · rfl
    · simpa [VInPart, cardFin_true] using (show cardFin n X + cardFin n Y ≤ n by omega)
  · intro M hlen hM
    apply extend_with_residual G M hM
    have hA := cardFin_compl (fun a : Fin n => a ∈ M.map Prod.fst)
    have hB := cardFin_compl (fun b : Fin n => b ∈ M.map Prod.snd)
    rw [cardFin_mem_list hM.1, List.length_map, hlen] at hA
    rw [cardFin_mem_list hM.2.1, List.length_map, hlen] at hB
    apply kn_minus_rectangle_pm_of_size X Y
    · change cardFin n (fun a => a ∉ M.map Prod.fst) = cardFin n (fun b => b ∉ M.map Prod.snd)
      omega
    · change cardFin n X + cardFin n Y ≤ cardFin n (fun b => b ∉ M.map Prod.snd)
      omega

/-- Removing a rectangle with `|X|+|Y| ≤ n−2` leaves a brace, for `n ≥ 3`. -/
theorem kn_minus_rectangle_is_brace (X Y : Fin n → Prop) (hn : 3 ≤ n)
    (h : 2 + cardFin n X + cardFin n Y ≤ n) : (knMinusRectangle X Y).IsBrace := by
  let G := knMinusRectangle X Y
  have hex (P : Fin n → Prop) (hP : cardFin n P < n) : ∃ v, ¬ P v := by
    have hc := cardFin_compl P
    exact cardFin_pos_iff.mp (by omega)
  obtain ⟨a₀, ha₀⟩ := hex X (by omega)
  obtain ⟨b₀, hb₀⟩ := hex Y (by omega)
  have root (v : V n) : G.ReachIn (fun _ => True) (.inl a₀) v := by
    have toB (b : Fin n) : G.ReachIn (fun _ => True) (.inl a₀) (.inr b) :=
      ReachIn.step (ReachIn.refl trivial) trivial (fun e => ha₀ e.1)
    cases v with
    | inr b => exact toB b
    | inl a => exact ReachIn.step (toB b₀) trivial (fun e => hb₀ e.2)
  exact ⟨⟨⟨.inl a₀, trivial⟩, fun x y _ _ => G.reachIn_trans (G.reachIn_symm (root x)) (root y)⟩,
    Or.inr ⟨hn, kn_minus_rectangle_m_extendable X Y 2 h⟩⟩

private theorem choose_vertices (P : Fin n → Prop) {m : Nat} (h : m ≤ cardFin n P) :
    ∃ f : Fin m → Fin n, (∀ i j, f i = f j → i = j) ∧ ∀ i, P (f i) := by
  have hlen := length_vertexList P
  let f (i : Fin m) := (vertexList P)[i.val]'(by omega)
  refine ⟨f, fun i j heq => Fin.ext ((nodup_vertexList P).getElem_inj.mp heq), ?_⟩
  exact fun i => mem_vertexList.mp (List.getElem_mem (l := vertexList P) (n := i.val) (by omega))

/-- Alternate `m` vertices from each shore of a complete bipartite subgraph. -/
private theorem cycle_in_complete_submatrix (G : BipGraph n) (X Y : Fin n → Prop)
    (hcomplete : ∀ a b, ¬ X a → ¬ Y b → G.adjAB a b) {m : Nat} (hm : 2 ≤ m)
    (hA : m + cardFin n X ≤ n) (hB : m + cardFin n Y ≤ n) :
    ∃ C : G.SimpleCycle, C.verts.length = 2*m ∧
      (∀ a, X a → (.inl a : V n) ∉ C.verts) ∧ (∀ b, Y b → (.inr b : V n) ∉ C.verts) := by
  have hcx := cardFin_compl X
  have hcy := cardFin_compl Y
  obtain ⟨a, aInj, ha⟩ := choose_vertices (fun x => ¬ X x) (m := m) (by omega)
  obtain ⟨b, bInj, hb⟩ := choose_vertices (fun x => ¬ Y x) (m := m) (by omega)
  let vertex (i : Fin (2*m)) : V n :=
    if i.val % 2 = 0 then .inl (a ⟨i.val / 2, by omega⟩) else .inr (b ⟨i.val / 2, by omega⟩)
  let verts := (List.finRange (2*m)).map vertex
  have hlen : verts.length = 2*m := by simp [verts]
  have hinj (i j : Fin (2*m)) (hij : vertex i = vertex j) : i = j := by
    by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0 <;> simp only [vertex, hi, hj, ite_true, ite_false] at hij
    · have hhalf := congrArg Fin.val (aInj _ _ (Sum.inl.inj hij))
      apply Fin.ext
      dsimp at hhalf
      omega
    · exact (Sum.inl_ne_inr hij).elim
    · exact (Sum.inr_ne_inl hij).elim
    · have hhalf := congrArg Fin.val (bInj _ _ (Sum.inr.inj hij))
      apply Fin.ext
      dsimp at hhalf
      omega
  have hget (i : Nat) (hi : i < verts.length) : verts[i] = vertex ⟨i, by omega⟩ := by
    simp only [verts, List.getElem_map, List.getElem_finRange]
    rfl
  let C : G.SimpleCycle := {
    verts := verts
    len_ge := by omega
    nodup := list_nodup_map vertex hinj (List.nodup_finRange _)
    edges := by
      intro i
      rw [hget i.val i.isLt, hget ((i.val+1) % verts.length) (Nat.mod_lt _ (by omega))]
      have par : ((i.val+1) % verts.length) % 2 = (i.val+1) % 2 := by
        by_cases hlt : i.val+1 < verts.length
        · rw [Nat.mod_eq_of_lt hlt]
        · have heq : i.val+1 = verts.length := by omega
          rw [heq, Nat.mod_self]
          omega
      by_cases even : i.val % 2 = 0
      · have odd : ((i.val+1) % verts.length) % 2 ≠ 0 := by omega
        simp only [vertex, even, odd, ite_true, ite_false]
        exact hcomplete _ _ (ha _) (hb _)
      · have nextEven : ((i.val+1) % verts.length) % 2 = 0 := by omega
        simp only [vertex, even, nextEven, ite_true, ite_false]
        exact hcomplete _ _ (ha _) (hb _) }
  refine ⟨C, hlen, ?_, ?_⟩
  · intro x hx hmem
    obtain ⟨i, _, heq⟩ := List.mem_map.mp (show Sum.inl x ∈ verts from hmem)
    by_cases even : i.val % 2 = 0 <;> simp only [vertex, even, ite_true, ite_false] at heq
    · exact (ha _) ((Sum.inl.inj heq).symm ▸ hx)
    · exact Sum.inr_ne_inl heq
  · intro y hy hmem
    obtain ⟨i, _, heq⟩ := List.mem_map.mp (show Sum.inr y ∈ verts from hmem)
    by_cases even : i.val % 2 = 0 <;> simp only [vertex, even, ite_true, ite_false] at heq
    · exact Sum.inl_ne_inr heq
    · exact (hb _) ((Sum.inr.inj heq).symm ▸ hy)

/-- There is a cycle of length `2m` outside both sides of the missing rectangle if they fit. -/
theorem kn_minus_rectangle_cycle_avoiding (X Y : Fin n → Prop) {m : Nat} (hm : 2 ≤ m)
    (hA : m + cardFin n X ≤ n) (hB : m + cardFin n Y ≤ n) :
    ∃ C : (knMinusRectangle X Y).SimpleCycle, C.verts.length = 2*m ∧
      (∀ a, X a → (.inl a : V n) ∉ C.verts) ∧ (∀ b, Y b → (.inr b : V n) ∉ C.verts) :=
  cycle_in_complete_submatrix _ X Y (fun _ _ hx _ e => hx e.1) hm hA hB

/-- The shortest nonconformal cycle has length `2(n−|X|−|Y|+1)` under the brace bound. -/
theorem kn_minus_rectangle_exists_nonconformal_cycle (X Y : Fin n → Prop)
    (hX : 0 < cardFin n X) (hY : 0 < cardFin n Y)
    (hsize : 2 + cardFin n X + cardFin n Y ≤ n) :
    ∃ C : (knMinusRectangle X Y).SimpleCycle,
      C.verts.length = 2*(n - (cardFin n X + cardFin n Y) + 1) ∧
      ¬ (knMinusRectangle X Y).HasPerfectMatchingOut (fun v => v ∉ C.verts) := by
  let m := n - (cardFin n X + cardFin n Y) + 1
  obtain ⟨C, hlen, hA, hB⟩ := kn_minus_rectangle_cycle_avoiding X Y (m := m)
    (by dsimp [m]; omega) (by dsimp [m]; omega) (by dsimp [m]; omega)
  refine ⟨C, hlen, ?_⟩
  obtain ⟨ha, hb⟩ := C.residual_shore_sizes
  intro hp
  have h := (kn_minus_rectangle_pm_iff X Y _ (ha.trans hb.symm)).mp hp
  have hleft : cardFin n (fun a => (.inl a : V n) ∉ C.verts ∧ X a) = cardFin n X :=
    cardFin_congr (fun a => ⟨And.right, fun hx => ⟨hA a hx, hx⟩⟩)
  have hright : cardFin n (fun b => (.inr b : V n) ∉ C.verts ∧ Y b) = cardFin n Y :=
    cardFin_congr (fun b => ⟨And.right, fun hy => ⟨hB b hy, hy⟩⟩)
  rw [hleft, hright, hb, hlen] at h
  dsimp [m] at h
  omega

private theorem select_subpredicate (P : Fin n → Prop) {k : Nat} (hk : k ≤ cardFin n P) :
    ∃ S : Fin n → Prop, (∀ a, S a → P a) ∧ cardFin n S = k := by
  let l := (vertexList P).take k
  refine ⟨fun a => a ∈ l, fun _ h => mem_vertexList.mp (List.mem_of_mem_take h), ?_⟩
  rw [cardFin_mem_list ((List.take_sublist _ _).nodup (nodup_vertexList P))]
  simp [List.length_take, Nat.min_eq_left hk]

private theorem matching_list_of_pm (G : BipGraph n) (UA UB : Fin n → Prop)
    (pm : G.PerfectMatchingOut (VInPart UA UB)) :
    ∃ M : List (Fin n × Fin n), G.IsMatchingIn UA UB M ∧ M.length = cardFin n UA := by
  let L := vertexList UA
  let M := L.map (fun a => (a, pm.mate a))
  refine ⟨M, ⟨?_, ?_, ?_⟩, by simp [M,L]⟩
  · simpa [M, L, List.map_map, Function.comp_def] using nodup_vertexList UA
  · change List.Pairwise (· ≠ ·) (M.map Prod.snd)
    simp only [M, List.map_map, Function.comp_def, List.pairwise_map]
    exact (nodup_vertexList UA).imp_of_mem (fun ha hb hne eq =>
      hne (pm.inj _ _ (mem_vertexList.mp ha) (mem_vertexList.mp hb) eq))
  · intro e he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    have hU := mem_vertexList.mp ha
    exact ⟨hU, pm.adj _ hU⟩

private theorem endpoint_count_bound {l : List (Fin n)} (hl : l.Nodup) (U P : Fin n → Prop)
    (hU : ∀ a ∈ l, U a) : listCard l P ≤ cardFin n (fun a => U a ∧ P a) := by
  exact listCard_le_of_inj hl id P (fun a => U a ∧ P a)
    (fun a ha hP => ⟨List.mem_finRange _, hU a ha, hP⟩) (fun _ _ _ _ _ _ eq => eq)

private theorem card_trimmed_intersection (U X D : Fin n → Prop) (hD : ∀ a, D a → U a ∧ X a) :
    cardFin n (fun a => (U a ∧ ¬ D a) ∧ X a) + cardFin n D = cardFin n (fun a => U a ∧ X a) := by
  have hcard : cardFin n (fun a => (U a ∧ ¬ D a) ∧ X a) = cardFin n (fun a => (U a ∧ X a) ∧ ¬ D a) :=
    cardFin_congr fun _ => ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩, fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  rw [hcard]
  exact cardFin_sdiff_add hD

/-- The maximum cardinality of a matching in a balanced induced subgraph missing a rectangle.
For retained counts `x,y` inside the rectangle and shore size `k`, this is `k−(x+y−k)`,
where natural subtraction truncates at zero. -/
theorem kn_minus_rectangle_matching_number (X Y UA UB : Fin n → Prop)
    (hbal : cardFin n UA = cardFin n UB) :
    let k := cardFin n UB
    let x := cardFin n (fun a => UA a ∧ X a)
    let y := cardFin n (fun b => UB b ∧ Y b)
    let G := knMinusRectangle X Y
    (∃ M, G.IsMatchingIn UA UB M ∧ M.length = k - (x+y-k)) ∧
      ∀ M, G.IsMatchingIn UA UB M → M.length ≤ k - (x+y-k) := by
  intro k x y G
  have hx : x ≤ k := Nat.le_trans (cardFin_mono (P := fun a => UA a ∧ X a) (Q := UA) (fun _ h => h.1)) (Nat.le_of_eq hbal)
  have hy : y ≤ k := cardFin_mono fun _ h => h.1
  constructor
  · let d := x+y-k
    obtain ⟨DA, DA_sub, DA_card⟩ := select_subpredicate (fun a => UA a ∧ X a) (k := d) (by change d ≤ x; omega)
    obtain ⟨DB, DB_sub, DB_card⟩ := select_subpredicate (fun b => UB b ∧ Y b) (k := d) (by change d ≤ y; omega)
    let A' := fun a => UA a ∧ ¬ DA a
    let B' := fun b => UB b ∧ ¬ DB b
    have hA : cardFin n A' + d = k := by
      rw [← DA_card]
      exact (cardFin_sdiff_add (fun a ha => (DA_sub a ha).1)).trans hbal
    have hB : cardFin n B' + d = k := by
      rw [← DB_card]
      exact cardFin_sdiff_add (fun b hb => (DB_sub b hb).1)
    have hx' : cardFin n (fun a => A' a ∧ X a) + d = x := by
      rw [← DA_card]
      exact card_trimmed_intersection UA X DA DA_sub
    have hy' : cardFin n (fun b => B' b ∧ Y b) + d = y := by
      rw [← DB_card]
      exact card_trimmed_intersection UB Y DB DB_sub
    have hp : G.HasPerfectMatchingOut (VInPart A' B') := by
      apply (kn_minus_rectangle_pm_iff X Y _ (show cardFin n A' = cardFin n B' by omega)).mpr
      change cardFin n (fun a => A' a ∧ X a) + cardFin n (fun b => B' b ∧ Y b) ≤ cardFin n B'
      dsimp only [d] at hA hB hx' hy'
      omega
    obtain ⟨pm⟩ := hp
    obtain ⟨M, hM, hm⟩ := matching_list_of_pm G A' B' pm
    refine ⟨M, ⟨hM.1, hM.2.1, ?_⟩, by dsimp [d] at hA; omega⟩
    intro e he
    have h := hM.2.2 e he
    exact ⟨h.1.1, h.2.1.1, h.2.2⟩
  · intro M hM
    have coverLeft : ∀ a ∈ M.map Prod.fst, UA a := by
      intro a ha
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
      exact (hM.2.2 e he).1
    have coverRight : ∀ b ∈ M.map Prod.snd, UB b := by
      intro b hb
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hb
      exact (hM.2.2 e he).2.1
    have hml := cardFin_mono coverLeft
    rw [cardFin_mem_list hM.1, List.length_map, hbal] at hml
    change M.length ≤ k at hml
    have houtsA := endpoint_count_bound hM.1 UA (fun a => ¬ X a) coverLeft
    have houtsB := endpoint_count_bound hM.2.1 UB (fun b => ¬ Y b) coverRight
    rw [listCard_map] at houtsA houtsB
    have hx_ne_y : listCard M (fun e => X e.1) ≤ listCard M (fun e => ¬ Y e.2) :=
      listCard_mono (fun e he heX heY => (hM.2.2 e he).2.2 ⟨heX, heY⟩)
    have hcounts := listCard_compl M (fun e => X e.1)
    have htotalA := cardFin_add_compl UA X
    have htotalB := cardFin_add_compl UB Y
    change x + _ = _ at htotalA
    change y + _ = k at htotalB
    rw [hbal] at htotalA
    change x + _ = k at htotalA
    omega

/-- Every matching on the retained shores leaves at least `j` right vertices unmatched. -/
def MatchingDeficitAtLeast (G : BipGraph n) (R : V n → Prop) (j : Nat) : Prop :=
  ∀ M, G.IsMatchingIn (fun a => R (.inl a)) (fun b => R (.inr b)) M →
    M.length + j ≤ cardFin n (fun b => R (.inr b))

theorem kn_minus_rectangle_deficit_iff (X Y : Fin n → Prop) (R : V n → Prop) (j : Nat)
    (hbal : cardFin n (fun a => R (.inl a)) = cardFin n (fun b => R (.inr b))) :
    (knMinusRectangle X Y).MatchingDeficitAtLeast R j ↔
      j ≤ cardFin n (fun a => R (.inl a) ∧ X a) + cardFin n (fun b => R (.inr b) ∧ Y b)
        - cardFin n (fun b => R (.inr b)) := by
  obtain ⟨⟨M, hM, hlen⟩, upper⟩ := kn_minus_rectangle_matching_number X Y _ _ hbal
  have hx : cardFin n (fun a => R (.inl a) ∧ X a) ≤ cardFin n (fun a => R (.inl a)) :=
    cardFin_mono fun _ h => h.1
  have hy : cardFin n (fun b => R (.inr b) ∧ Y b) ≤ cardFin n (fun b => R (.inr b)) :=
    cardFin_mono fun _ h => h.1
  constructor
  · intro hd
    have h := hd M hM
    omega
  · intro h K hK
    have hm := upper K hK
    omega

/-- For every positive attainable deficit, give an optimal cycle and certify its exact deficit. -/
theorem kn_minus_rectangle_shortest_deficit_cycle (X Y : Fin n → Prop) {j : Nat}
    (hj : 1 ≤ j) (hjX : j ≤ cardFin n X) (hjY : j ≤ cardFin n Y)
    (hsize : 2 + cardFin n X + cardFin n Y ≤ n) :
    let G := knMinusRectangle X Y
    let m := n - (cardFin n X + cardFin n Y) + j
    (∀ C : G.SimpleCycle, G.MatchingDeficitAtLeast (fun v => v ∉ C.verts) j → 2*m ≤ C.verts.length) ∧
      ∃ C : G.SimpleCycle, C.verts.length = 2*m ∧
        G.MatchingDeficitAtLeast (fun v => v ∉ C.verts) j ∧
        ¬ G.MatchingDeficitAtLeast (fun v => v ∉ C.verts) (j+1) := by
  intro G m
  constructor
  · intro C hc
    obtain ⟨ha,hb⟩ := C.residual_shore_sizes
    have h := (kn_minus_rectangle_deficit_iff X Y _ j (ha.trans hb.symm)).mp hc
    have hx : cardFin n (fun a => (.inl a : V n) ∉ C.verts ∧ X a) ≤ cardFin n X :=
      cardFin_mono fun _ z => z.2
    have hy : cardFin n (fun b => (.inr b : V n) ∉ C.verts ∧ Y b) ≤ cardFin n Y :=
      cardFin_mono fun _ z => z.2
    dsimp only [m]
    omega
  · obtain ⟨C,hlen,hA,hB⟩ := kn_minus_rectangle_cycle_avoiding X Y (m := m)
      (by dsimp [m]; omega) (by dsimp [m]; omega) (by dsimp [m]; omega)
    obtain ⟨ha,hb⟩ := C.residual_shore_sizes
    have hleft : cardFin n (fun a => (.inl a : V n) ∉ C.verts ∧ X a) = cardFin n X :=
      cardFin_congr (fun a => ⟨And.right, fun hx => ⟨hA a hx, hx⟩⟩)
    have hright : cardFin n (fun b => (.inr b : V n) ∉ C.verts ∧ Y b) = cardFin n Y :=
      cardFin_congr (fun b => ⟨And.right, fun hy => ⟨hB b hy, hy⟩⟩)
    refine ⟨C, hlen, ?_⟩
    change (knMinusRectangle X Y).MatchingDeficitAtLeast _ j ∧
      ¬ (knMinusRectangle X Y).MatchingDeficitAtLeast _ (j+1)
    rw [kn_minus_rectangle_deficit_iff X Y _ j (ha.trans hb.symm),
      kn_minus_rectangle_deficit_iff X Y _ (j+1) (ha.trans hb.symm), hleft, hright, hb, hlen]
    dsimp [m]
    omega

/-- Deleting the cycle leaves the given vertex isolated. -/
def SimpleCycle.Isolates {G : BipGraph n} (C : G.SimpleCycle) (v : V n) : Prop :=
  v ∉ C.verts ∧ ∀ w, G.adj v w → w ∈ C.verts

private theorem subset_of_same_card {P Q : Fin n → Prop} (hsub : ∀ a, P a → Q a)
    (hcard : cardFin n P = cardFin n Q) {a : Fin n} (ha : Q a) : P a :=
  Classical.byContradiction fun hn => (Nat.ne_of_lt (cardFin_strict_mono hsub ⟨a, hn, ha⟩)) hcard

/-- The first isolating cycle has length `2(n−max(|X|,|Y|))`. -/
theorem kn_minus_rectangle_shortest_isolating_cycle (X Y : Fin n → Prop)
    (hX : 0 < cardFin n X) (hY : 0 < cardFin n Y) (hsize : 2 + cardFin n X + cardFin n Y ≤ n) :
    let G := knMinusRectangle X Y
    let threshold := 2*(n - max (cardFin n X) (cardFin n Y))
    (∀ (C : G.SimpleCycle) (v : V n), C.Isolates v → threshold ≤ C.verts.length) ∧
      ∃ (C : G.SimpleCycle) (v : V n), C.verts.length = threshold ∧ C.Isolates v := by
  intro G threshold
  classical
  constructor
  · intro C v hiso
    obtain ⟨ha,hb⟩ := C.residual_shore_sizes
    dsimp [threshold]
    cases v with
    | inl a =>
      have hsub : cardFin n (fun b => (.inr b : V n) ∉ C.verts) ≤ cardFin n Y := by
        apply cardFin_mono
        intro b hn
        exact Classical.byContradiction fun hny => hn (hiso.2 (.inr b) (fun e => hny e.2))
      omega
    | inr b =>
      have hsub : cardFin n (fun a => (.inl a : V n) ∉ C.verts) ≤ cardFin n X := by
        apply cardFin_mono
        intro a hn
        exact Classical.byContradiction fun hnx => hn (hiso.2 (.inl a) (fun e => hnx e.1))
      omega
  · by_cases hle : cardFin n X ≤ cardFin n Y
    · obtain ⟨a,ha⟩ := cardFin_pos_iff.mp hX
      let m := n - cardFin n Y
      obtain ⟨C,hlen,hA,hB⟩ := cycle_in_complete_submatrix G (fun x => x=a) Y
        (fun _ _ _ hy e => hy e.2) (m := m) (by dsimp [m]; omega)
        (by rw [cardFin_singleton]; dsimp [m]; omega) (by dsimp [m]; omega)
      have hrB := C.residual_shore_sizes.2
      rw [hlen] at hrB
      have heq : cardFin n Y = cardFin n (fun b => (.inr b : V n) ∉ C.verts) := by
        dsimp [m] at hrB
        omega
      refine ⟨C, .inl a, by simpa [threshold, Nat.max_eq_right hle, m] using hlen, hA a rfl, ?_⟩
      intro w hed
      cases w with
      | inl _ => exact False.elim hed
      | inr b => exact Classical.byContradiction (fun hn => hed ⟨ha, subset_of_same_card hB heq hn⟩)
    · obtain ⟨b,hb⟩ := cardFin_pos_iff.mp hY
      let m := n - cardFin n X
      obtain ⟨C,hlen,hA,hB⟩ := cycle_in_complete_submatrix G X (fun y => y=b)
        (fun _ _ hx _ e => hx e.1) (m := m) (by dsimp [m]; omega)
        (by dsimp [m]; omega) (by rw [cardFin_singleton]; dsimp [m]; omega)
      have hrA := C.residual_shore_sizes.1
      rw [hlen] at hrA
      have heq : cardFin n X = cardFin n (fun a => (.inl a : V n) ∉ C.verts) := by
        dsimp [m] at hrA
        omega
      refine ⟨C, .inr b, by simpa [threshold, Nat.max_eq_left (show cardFin n Y ≤ cardFin n X by omega), m]
        using hlen, hB b rfl, ?_⟩
      intro w hed
      cases w with
      | inr _ => exact False.elim hed
      | inl a => exact Classical.byContradiction (fun hn => hed ⟨subset_of_same_card hA heq hn, hb⟩)

private theorem card_initial_segment {k : Nat} (hk : k ≤ n) :
    cardFin n (fun a => a.val < k) = k := by
  let f : Fin k → Fin n := fun i => ⟨i.val, by omega⟩
  have h := cardFin_eq_of_bij f (fun _ => True) (fun a => a.val < k) (fun i _ => i.isLt)
    (fun a _ b _ he => Fin.ext (congrArg (fun z : Fin n => z.val) he))
    (fun b hb => ⟨⟨b.val, hb⟩, trivial, rfl⟩)
  rw [cardFin_true] at h
  exact h.symm

/-- Braces with a nonconformal 6-cycle whose first isolating cycle has unbounded length. -/
theorem kn_minus_rectangle_unbounded_isolation_gap (h : Nat) (hh : 2 ≤ h) :
    let X := fun a : Fin (2*h+2) => a.val < h
    let G := knMinusRectangle X X
    G.IsBrace ∧
      (∀ C : G.SimpleCycle, C.verts.length < 6 → G.HasPerfectMatchingOut (fun v => v ∉ C.verts)) ∧
      (∃ C : G.SimpleCycle, C.verts.length = 6 ∧ ¬ G.HasPerfectMatchingOut (fun v => v ∉ C.verts)) ∧
      (∀ (C : G.SimpleCycle) (v : V (2*h+2)), C.Isolates v → 2*h+4 ≤ C.verts.length) ∧
      ∃ (C : G.SimpleCycle) (v : V (2*h+2)), C.verts.length = 2*h+4 ∧ C.Isolates v := by
  intro X G
  have hx : cardFin (2*h+2) X = h := card_initial_segment (by omega)
  have pos : 0 < cardFin (2*h+2) X := by omega
  have size : 2 + cardFin (2*h+2) X + cardFin (2*h+2) X ≤ 2*h+2 := by omega
  have len := kn_minus_rectangle_exists_nonconformal_cycle X X pos pos size
  have iso := kn_minus_rectangle_shortest_isolating_cycle X X pos pos size
  dsimp only at iso
  rw [hx] at len iso
  simp only [Nat.max_self] at iso
  have h6 : 2 * (2*h+2 - (h+h) + 1) = 6 := by omega
  have hIso : 2 * (2*h+2 - h) = 2*h+4 := by omega
  rw [h6] at len
  rw [hIso] at iso
  refine ⟨kn_minus_rectangle_is_brace X X (by omega) size, ?_, len, iso⟩
  intro C hshort
  obtain ⟨ha,hb⟩ := C.residual_shore_sizes
  apply kn_minus_rectangle_pm_of_size X X _ (ha.trans hb.symm)
  change cardFin (2*h+2) X + cardFin (2*h+2) X ≤ cardFin (2*h+2) (fun b => (.inr b : V (2*h+2)) ∉ C.verts)
  omega

private theorem select_prioritizing (P : Fin n → Prop) (k : Nat) (hk : k ≤ n) :
    ∃ U : Fin n → Prop, cardFin n U = k ∧
      cardFin n (fun a => U a ∧ P a) = min k (cardFin n P) := by
  by_cases h : k ≤ cardFin n P
  · obtain ⟨U, sub, card⟩ := select_subpredicate P h
    refine ⟨U, card, ?_⟩
    rw [Nat.min_eq_left h, ← card]
    exact cardFin_congr (fun a => ⟨And.left, fun ha => ⟨ha, sub a ha⟩⟩)
  · have hcompl := cardFin_compl P
    obtain ⟨S, sub, card⟩ := select_subpredicate (fun a => ¬ P a) (k := k-cardFin n P) (by omega)
    refine ⟨fun a => P a ∨ S a, ?_, ?_⟩
    · rw [cardFin_union_disjoint (P := P) (Q := S) (fun a z => sub a z.2 z.1), card]
      omega
    · rw [Nat.min_eq_right (by omega)]
      exact cardFin_congr (fun _ => ⟨And.right, fun ha => ⟨Or.inl ha, ha⟩⟩)

/-- In the range `d < n`, a nonempty missing rectangle in a matchable graph
has exact extension degree `n−|X|−|Y|`. -/
theorem kn_minus_rectangle_m_extendable_iff (X Y : Fin n → Prop) {d : Nat}
    (hd : d < n) (hX : 0 < cardFin n X) (hY : 0 < cardFin n Y)
    (hsize : cardFin n X + cardFin n Y ≤ n) :
    (knMinusRectangle X Y).IsMExtendable d ↔ d + cardFin n X + cardFin n Y ≤ n := by
  classical
  refine ⟨?_, kn_minus_rectangle_m_extendable X Y d⟩
  intro hext
  apply Classical.byContradiction
  intro hbad
  let G := knMinusRectangle X Y
  let k := n-d
  obtain ⟨UA,hA,hx⟩ := select_prioritizing X k (by dsimp [k]; omega)
  obtain ⟨UB,hB,hy⟩ := select_prioritizing Y k (by dsimp [k]; omega)
  have hsum : k < cardFin n (fun a => UA a ∧ X a) + cardFin n (fun b => UB b ∧ Y b) := by
    rw [hx,hy]
    dsimp [k]
    omega
  let FA := fun a => ¬ UA a
  let FB := fun b => ¬ UB b
  have fA : cardFin n FA = d := by
    have hc := cardFin_compl UA
    change cardFin n UA + cardFin n FA = n at hc
    dsimp [k] at hA
    omega
  have fB : cardFin n FB = d := by
    have hc := cardFin_compl UB
    change cardFin n UB + cardFin n FB = n at hc
    dsimp [k] at hB
    omega
  have hpart (P U : Fin n → Prop) :
      cardFin n (fun a => U a ∧ P a) + cardFin n (fun a => ¬ U a ∧ P a) = cardFin n P := by
    simpa only [and_comm] using cardFin_add_compl P U
  have hp : G.HasPerfectMatchingOut (VInPart FA FB) := by
    apply (kn_minus_rectangle_pm_iff X Y _ (fA.trans fB.symm)).mpr
    change cardFin n (fun a => ¬ UA a ∧ X a) + cardFin n (fun b => ¬ UB b ∧ Y b) ≤ cardFin n FB
    have cx := hpart X UA
    have cy := hpart Y UB
    dsimp [k] at hsum
    omega
  obtain ⟨pm⟩ := hp
  obtain ⟨M,hM,hlen⟩ := matching_list_of_pm G FA FB pm
  have lengthD := hlen.trans fA
  have hfull : G.IsMatchingIn (fun _ => True) (fun _ => True) M :=
    ⟨hM.1, hM.2.1, fun e he => ⟨trivial,trivial,(hM.2.2 e he).2.2⟩⟩
  obtain ⟨q,hq⟩ := hext.2 M lengthD hfull
  have covered : ∀ b, FB b → b ∈ M.map Prod.snd := by
    apply fun b hb => subset_of_same_card (P := fun b => b ∈ M.map Prod.snd) (Q := FB) ?_ ?_ hb
    · intro z hz
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
      exact (hM.2.2 e he).2.1
    · rw [cardFin_mem_list hM.2.1, List.length_map, lengthD, fB]
  have mateRetained (a) (ha : UA a) : UB (q.mate a) := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨e,he,heq⟩ := List.mem_map.mp (covered (q.mate a) hn)
    have eq := q.inj e.1 a trivial trivial ((hq e he).trans heq)
    exact (hM.2.2 e he).1 (eq.symm ▸ ha)
  have hinj : cardFin n (fun a => UA a ∧ X a) ≤ cardFin n (fun b => UB b ∧ ¬ Y b) := by
    apply cardFin_le_of_inj q.mate
    · rintro a ⟨ha,hxa⟩
      exact ⟨mateRetained a ha, fun hyb => (q.adj a trivial).2 ⟨hxa,hyb⟩⟩
    · exact fun a _ b _ eq => q.inj _ _ trivial trivial eq
  have htot := cardFin_add_compl UB Y
  omega

end GorskyKuske.BipGraph
