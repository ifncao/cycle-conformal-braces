/-
Copyright (c) 2026 Open Math Problems Contributors.
Lemma 6.4 (Parity-Swap Simple Cycle Obstruction):
Constructs a genuine simple cycle (`Nodup` vertex list of length `≥ 2|W|`) from
any bipartite separator `W = W_A ⊔ W_B` (`|W_A| ≥ 2` or `|W_B| ≥ 2`) and `k = |W|`
disjoint connected subgraphs `D_1, ..., D_k` where `W` touches every `D_j` and
`N_G(D_1) ⊆ W`, proving `D_1 \ V(C)` is isolated and forcing exact imbalance
constraints that contradict cycle-conformality.
-/
import GorskyKuske.Atoms

namespace GorskyKuske

open Classical

namespace BipGraph

section ParitySwap
variable {n : Nat}

/-- Predicate membership on `V n`: part `A` (`Sum.inl`) vs part `B` (`Sum.inr`). -/
def isPartA (x : V n) : Prop := match x with | .inl _ => True | .inr _ => False
def isPartB (x : V n) : Prop := match x with | .inl _ => False | .inr _ => True

@[simp] theorem isPartA_inl (a : Fin n) : isPartA (.inl a) := trivial
@[simp] theorem isPartA_inr (b : Fin n) : ¬ isPartA (.inr b) := id
@[simp] theorem isPartB_inr (b : Fin n) : isPartB (.inr b) := trivial
@[simp] theorem isPartB_inl (a : Fin n) : ¬ isPartB (.inl a) := id

theorem adj_flips_partA {G : BipGraph n} {x y : V n} (h : G.adj x y) :
    isPartA x ↔ ¬ isPartA y := by
  cases x <;> cases y <;> simp_all [adj, isPartA]

theorem isPartB_iff_not_isPartA (x : V n) : isPartB x ↔ ¬ isPartA x := by
  cases x <;> simp [isPartA, isPartB]

/-- Every `G.SimpleCycle` in the bipartite graph `G` automatically has even length `≥ 4`. -/
theorem SimpleCycle.len_even_ge_four (G : BipGraph n) (C : G.SimpleCycle) :
    4 ≤ C.verts.length ∧ C.verts.length % 2 = 0 := by
  have hlen3 : 3 ≤ C.verts.length := C.len_ge
  have halt : ∀ k : Nat, (hk : k < C.verts.length) →
      (isPartA (C.verts[k]'hk) ↔
        if k % 2 = 0 then isPartA (C.verts[0]'(by omega)) else ¬ isPartA (C.verts[0]'(by omega))) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hsk
      have hk : k < C.verts.length := by omega
      have ihk := ih hk
      have hadj := C.edges ⟨k, hk⟩
      have hmod : (k + 1) % C.verts.length = k + 1 := Nat.mod_eq_of_lt hsk
      have hadj' : G.adj (C.verts[k]'hk) (C.verts[k + 1]'hsk) := by
        simpa [hmod] using hadj
      have hflip := G.adj_flips_partA hadj'
      by_cases hm : k % 2 = 0
      · have hsm : (k + 1) % 2 ≠ 0 := by omega
        simp only [hm, ite_true, hsm, ite_false] at ihk ⊢
        exact ⟨fun hs h0 => hflip.mp (ihk.mpr h0) hs,
               fun hn0 => Classical.byContradiction fun hns => hn0 (ihk.mp (hflip.mpr hns))⟩
      · have hsm : (k + 1) % 2 = 0 := by omega
        simp only [hm, ite_false, hsm, ite_true] at ihk ⊢
        exact ⟨fun hs => Classical.byContradiction fun hn0 => hflip.mp (ihk.mpr hn0) hs,
               fun h0 => Classical.byContradiction fun hns => ihk.mp (hflip.mpr hns) h0⟩
  have hlast_lt : C.verts.length - 1 < C.verts.length := by omega
  have hwrap_mod : ((C.verts.length - 1) + 1) % C.verts.length = 0 := by
    have h1 : (C.verts.length - 1) + 1 = C.verts.length := by omega
    rw [h1, Nat.mod_self]
  have hadj_wrap : G.adj (C.verts[C.verts.length - 1]'hlast_lt) (C.verts[0]'(by omega)) := by
    have he := C.edges ⟨C.verts.length - 1, hlast_lt⟩
    simpa [hwrap_mod] using he
  have hflip_wrap := G.adj_flips_partA hadj_wrap
  have halt_last := halt (C.verts.length - 1) hlast_lt
  have heven : C.verts.length % 2 = 0 := by
    exact Classical.byContradiction fun hodd => by
      have hm : (C.verts.length - 1) % 2 = 0 := by omega
      simp only [hm, ite_true] at halt_last
      by_cases h0 : isPartA (C.verts[0]'(by omega))
      · exact hflip_wrap.mp (halt_last.mpr h0) h0
      · exact h0 (halt_last.mp (hflip_wrap.mpr h0))
  exact ⟨by omega, heven⟩

/-- Clean `IsSimplePathIn` accessors so no downstream proof counts `.2` projections. -/
theorem IsSimplePathIn.ne_nil {G : BipGraph n} {U : V n → Prop} {p : List (V n)} {u v : V n}
    (h : G.IsSimplePathIn U p u v) : p ≠ [] := h.1
theorem IsSimplePathIn.nodup {G : BipGraph n} {U : V n → Prop} {p : List (V n)} {u v : V n}
    (h : G.IsSimplePathIn U p u v) : p.Nodup := h.2.1
theorem IsSimplePathIn.first {G : BipGraph n} {U : V n → Prop} {p : List (V n)} {u v : V n}
    (h : G.IsSimplePathIn U p u v) : firstOpt p = some u := h.2.2.1
theorem IsSimplePathIn.last {G : BipGraph n} {U : V n → Prop} {p : List (V n)} {u v : V n}
    (h : G.IsSimplePathIn U p u v) : lastOpt p = some v := h.2.2.2.1
theorem IsSimplePathIn.mem {G : BipGraph n} {U : V n → Prop} {p : List (V n)} {u v : V n}
    (h : G.IsSimplePathIn U p u v) : ∀ z ∈ p, U z := h.2.2.2.2.1
theorem IsSimplePathIn.chain {G : BipGraph n} {U : V n → Prop} {p : List (V n)} {u v : V n}
    (h : G.IsSimplePathIn U p u v) : G.AdjChain p := h.2.2.2.2.2

/-- Build a `List α` preserving elements of `l` satisfying `P`. -/
noncomputable def listOfPred {α : Type _} (l : List α) (P : α → Prop) : List α :=
  match l with
  | [] => []
  | x :: xs => if P x then x :: listOfPred xs P else listOfPred xs P

theorem mem_listOfPred {α : Type _} {l : List α} {P : α → Prop} {x : α} :
    x ∈ listOfPred l P ↔ x ∈ l ∧ P x := by
  induction l with
  | nil => simp [listOfPred]
  | cons y ys ih =>
    dsimp only [listOfPred]
    split
    · rename_i hp
      rw [List.mem_cons, List.mem_cons]
      constructor
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, hp⟩
        · have := ih.mp h; exact ⟨Or.inr this.1, this.2⟩
      · rintro ⟨rfl | hy, hpx⟩
        · exact Or.inl rfl
        · exact Or.inr (ih.mpr ⟨hy, hpx⟩)
    · rename_i hnp
      rw [List.mem_cons]
      constructor
      · intro h; have := ih.mp h; exact ⟨Or.inr this.1, this.2⟩
      · rintro ⟨rfl | hy, hpx⟩
        · exact False.elim (hnp hpx)
        · exact ih.mpr ⟨hy, hpx⟩

theorem length_listOfPred {α : Type _} (l : List α) (P : α → Prop) :
    (listOfPred l P).length = listCard l P := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [listOfPred]
    rw [listCard_cons]
    split
    · simp [ih]; omega
    · simp [ih]

theorem nodup_listOfPred {α : Type _} {l : List α} (hl : l.Nodup) (P : α → Prop) :
    (listOfPred l P).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    dsimp only [listOfPred]
    split
    · refine List.nodup_cons.mpr ⟨?_, ih hl.2⟩
      intro hmem
      exact hl.1 (mem_listOfPred.mp hmem).1
    · exact ih hl.2

theorem listCard_sub_cardV {n : Nat} {q : List (V n)} (hq : q.Nodup) (P : V n → Prop) :
    listCard q P = cardV n (fun x => x ∈ q ∧ P x) := by
  rw [← length_listOfPred q P]
  have h1 := listCard_true (listOfPred q P)
  have hn := nodup_listOfPred hq P
  have hle1 : listCard (listOfPred q P) (fun _ => True) ≤
      cardV n (fun x => x ∈ q ∧ P x) := by
    apply listCard_le_of_inj hn id (fun _ => True) (fun x => x ∈ q ∧ P x)
    · intro x hx _; exact ⟨mem_allV x, mem_listOfPred.mp hx⟩
    · intro _ _ _ _ _ _ heq; exact heq
  have hle2 : cardV n (fun x => x ∈ q ∧ P x) ≤
      listCard (listOfPred q P) (fun _ => True) := by
    apply listCard_le_of_inj (nodup_allV n) id (fun x => x ∈ q ∧ P x) (fun _ => True)
    · intro x _ hx; exact ⟨mem_listOfPred.mpr hx, trivial⟩
    · intro _ _ _ _ _ _ heq; exact heq
  omega

/-- Exact bipartite vertex counts along any adjacency chain `q ≠ []`. -/
theorem adjChain_balance (G : BipGraph n) :
    ∀ q : List (V n), q ≠ [] → G.AdjChain q →
      ∀ u v : V n, firstOpt q = some u → lastOpt q = some v →
      (isPartA u ∧ isPartA v → listCard q isPartB + 1 = listCard q isPartA) ∧
      (isPartB u ∧ isPartB v → listCard q isPartA + 1 = listCard q isPartB) ∧
      ((isPartA u ↔ isPartB v) → listCard q isPartA = listCard q isPartB) := by
  intro q
  induction q with
  | nil => intro hne; exact False.elim (hne rfl)
  | cons x xs ih =>
    intro _ hchain u v hfst hlst
    have hxu : u = x := Option.some.inj hfst.symm
    subst hxu
    cases xs with
    | nil =>
      have hxv : v = u := Option.some.inj hlst.symm
      subst hxv
      cases v with
      | inl a =>
        simp only [listCard_cons, listCard_nil]
        refine ⟨fun _ => by simp [isPartA, isPartB],
          fun ⟨h, _⟩ => by simp [isPartB] at h,
          fun h => by have := h.mp (by simp [isPartA]); simp [isPartB] at this⟩
      | inr b =>
        simp only [listCard_cons, listCard_nil]
        refine ⟨fun ⟨h, _⟩ => by simp [isPartA] at h,
          fun _ => by simp [isPartA, isPartB],
          fun h => by have := h.mpr (by simp [isPartB]); simp [isPartA] at this⟩
    | cons y ys =>
      have hlst' : lastOpt (y :: ys) = some v := hlst
      have ih' := ih (by simp) hchain.2 y v rfl hlst'
      have hflip := G.adj_flips_partA hchain.1
      rcases ih' with ⟨ihAA, ihBB, ihAB⟩
      have hy_ab : isPartB y ↔ ¬ isPartA y := isPartB_iff_not_isPartA y
      have hL_A : listCard (u :: y :: ys) isPartA =
          (if isPartA u then 1 else 0) + listCard (y :: ys) isPartA := rfl
      have hL_B : listCard (u :: y :: ys) isPartB =
          (if isPartB u then 1 else 0) + listCard (y :: ys) isPartB := rfl
      rw [hL_A, hL_B]
      cases u with
      | inl a =>
        have hnyA : ¬ isPartA y := fun hy => (hflip.mp trivial) hy
        have hyB : isPartB y := hy_ab.mpr hnyA
        have hiA : (if isPartA (.inl a) then 1 else 0) = 1 := by simp [isPartA]
        have hiB : (if isPartB (.inl a) then 1 else 0) = 0 := by simp [isPartB]
        rw [hiA, hiB]
        refine ⟨fun ⟨_, hvA⟩ => ?_, fun ⟨hB, _⟩ => by simp [isPartB] at hB, fun hiff => ?_⟩
        · have hv_nb : ¬ isPartB v := fun hb => (isPartB_iff_not_isPartA v).mp hb hvA
          have heq := ihAB ⟨fun hy => absurd hy hnyA, fun hb => False.elim (hv_nb hb)⟩
          omega
        · have hvB : isPartB v := hiff.mp trivial
          have heq := ihBB ⟨hyB, hvB⟩
          omega
      | inr b =>
        have hyA : isPartA y := Classical.byContradiction fun hny => by
          have : isPartA (.inr b) := hflip.mpr hny
          simp [isPartA] at this
        have hiA : (if isPartA (.inr b) then 1 else 0) = 0 := by simp [isPartA]
        have hiB : (if isPartB (.inr b) then 1 else 0) = 1 := by simp [isPartB]
        rw [hiA, hiB]
        refine ⟨fun ⟨hA, _⟩ => by simp [isPartA] at hA, fun ⟨_, hvB⟩ => ?_, fun hiff => ?_⟩
        · have heq := ihAB ⟨fun _ => hvB, fun _ => hyA⟩
          omega
        · have hvA : isPartA v := Classical.byContradiction fun hnv => by
            have := hiff.mpr ((isPartB_iff_not_isPartA v).mpr hnv)
            simp [isPartA] at this
          have heq := ihAA ⟨hyA, hvA⟩
          omega

/-- Extract consecutive edge condition from `G.AdjChain l`. -/
theorem adjChain_getElem (G : BipGraph n) :
    ∀ (l : List (V n)), G.AdjChain l →
      ∀ (i : Nat) (hi : i + 1 < l.length), G.adj (l[i]'(by omega)) (l[i + 1]'hi)
  | [], _, i, hi => absurd hi (by simp)
  | [_], _, i, hi => absurd hi (by simp)
  | x :: y :: rest, hchain, 0, _ => hchain.1
  | x :: y :: rest, hchain, i + 1, hi =>
    adjChain_getElem G (y :: rest) hchain.2 i (Nat.lt_of_succ_lt_succ hi)

/-- Convert a duplicate-free list `l` with `l.length ≥ 3`, `AdjChain l`, and closing edge
`adj (last l) (first l)` into a `G.SimpleCycle`. -/
def simpleCycleOfChain (G : BipGraph n) (l : List (V n)) (hlen : 3 ≤ l.length)
    (hnodup : l.Nodup) (hchain : G.AdjChain l)
    (hwrap : G.adj (l[l.length - 1]'(by omega)) (l[0]'(by omega))) : G.SimpleCycle where
  verts := l
  len_ge := hlen
  nodup := hnodup
  edges i := by
    by_cases hlt : i.1 + 1 < l.length
    · have hmod : (i.1 + 1) % l.length = i.1 + 1 := Nat.mod_eq_of_lt hlt
      have he := G.adjChain_getElem l hchain i.1 hlt
      simpa [hmod] using he
    · have heq : i.1 = l.length - 1 := by omega
      have hmod : (i.1 + 1) % l.length = 0 := by
        have hlen_eq : i.1 + 1 = l.length := by omega
        rw [hlen_eq, Nat.mod_self]
      have hi_eq : l[i.1]'i.2 = l[l.length - 1]'(by omega) := by congr 1
      have hnext_eq : l[(i.1 + 1) % l.length]'(Nat.mod_lt _ (by omega)) = l[0]'(by omega) := by
        congr 1
      rw [hi_eq, hnext_eq]
      exact hwrap

/-- Concatenation of a list of lists. -/
def concatLists {α : Type _} : List (List α) → List α
  | [] => []
  | l :: ls => l ++ concatLists ls

theorem mem_concatLists {α : Type _} {L : List (List α)} {x : α} :
    x ∈ concatLists L ↔ ∃ ls ∈ L, x ∈ ls := by
  induction L with
  | nil => simp [concatLists]
  | cons l ls ih =>
    simp only [concatLists, List.mem_append, List.mem_cons]
    constructor
    · rintro (hl | hls)
      · exact ⟨l, Or.inl rfl, hl⟩
      · rcases ih.mp hls with ⟨s, hs, hxs⟩
        exact ⟨s, Or.inr hs, hxs⟩
    · rintro ⟨s, rfl | hs, hxs⟩
      · exact Or.inl hxs
      · exact Or.inr (ih.mpr ⟨s, hs, hxs⟩)

theorem nodup_concatLists_aux {α : Type _} :
    ∀ L : List (List α),
      (∀ ls ∈ L, ls.Nodup) →
      (∀ i j (hi : i < L.length) (hj : j < L.length), i ≠ j →
        ∀ x, x ∈ L[i]'hi → x ∉ L[j]'hj) →
      (concatLists L).Nodup
  | [], _, _ => List.nodup_nil
  | l :: ls, hn, hdisj => by
    rw [concatLists, List.nodup_append]
    refine ⟨hn l List.mem_cons_self, ?_, ?_⟩
    · apply nodup_concatLists_aux ls (fun s hs => hn s (List.mem_cons_of_mem l hs))
      intro i j hi hj hne x hxi hxj
      exact hdisj (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (by omega) x hxi hxj
    · intro x hxl y hyl heq
      subst heq
      rw [mem_concatLists] at hyl
      rcases hyl with ⟨s, hs, hxs⟩
      rcases List.mem_iff_getElem.mp hs with ⟨j, hj, rfl⟩
      exact hdisj 0 (j + 1) (by simp) (Nat.succ_lt_succ hj) (by omega) x hxl hxs

theorem adjChain_append_link (G : BipGraph n) :
    ∀ (l₁ l₂ : List (V n)), l₁ ≠ [] → l₂ ≠ [] →
      G.AdjChain l₁ → G.AdjChain l₂ →
      (∀ u v, lastOpt l₁ = some u → firstOpt l₂ = some v → G.adj u v) →
      G.AdjChain (l₁ ++ l₂)
  | [], _, h1, _, _, _, _ => False.elim (h1 rfl)
  | [x], [], _, h2, _, _, _ => False.elim (h2 rfl)
  | [x], y :: ys, _, _, _, hc2, hlink => ⟨hlink x y rfl rfl, hc2⟩
  | x :: a :: as, l₂, _, h2, hc1, hc2, hlink =>
    ⟨hc1.1, adjChain_append_link G (a :: as) l₂ (by simp) h2 hc1.2 hc2 hlink⟩

theorem firstOpt_concatLists_nonempty {α : Type _} :
    ∀ (L : List (List α)) (hL : L ≠ []), (∀ l ∈ L, l ≠ []) →
      firstOpt (concatLists L) = firstOpt (L[0]'(by cases L <;> simp_all))
  | [], h, _ => False.elim (h rfl)
  | l :: _, _, hne => by
    have hl : l ≠ [] := hne l List.mem_cons_self
    cases l with
    | nil => exact False.elim (hl rfl)
    | cons x xs => rfl

theorem lastOpt_concatLists_nonempty {α : Type _} :
    ∀ (L : List (List α)) (hL : L ≠ []), (∀ l ∈ L, l ≠ []) →
      lastOpt (concatLists L) = lastOpt (L[L.length - 1]'(by cases L <;> simp_all))
  | [], h, _ => False.elim (h rfl)
  | [l], _, _ => by simp [concatLists]
  | l₁ :: l₂ :: ls, _, hne => by
    have hls : l₂ :: ls ≠ [] := by simp
    have hrec := lastOpt_concatLists_nonempty (l₂ :: ls) hls
      (fun s hs => hne s (List.mem_cons_of_mem l₁ hs))
    have hc_ne : concatLists (l₂ :: ls) ≠ [] := by
      have hl₂ := hne l₂ (List.mem_cons_of_mem l₁ List.mem_cons_self)
      cases l₂ with
      | nil => exact False.elim (hl₂ rfl)
      | cons y ys => simp [concatLists]
    have hlast_app : ∀ (a b : List α), a ≠ [] → b ≠ [] → lastOpt (a ++ b) = lastOpt b := by
      intro a b ha hb
      induction a with
      | nil => exact False.elim (ha rfl)
      | cons x xs iha =>
        cases xs with
        | nil => exact lastOpt_cons_ne_nil x b hb
        | cons z zs => exact iha (by simp)
    rw [concatLists, hlast_app l₁ (concatLists (l₂ :: ls)) (hne l₁ List.mem_cons_self) hc_ne, hrec]
    rfl

theorem adjChain_concatLists_aux (G : BipGraph n) :
    ∀ L : List (List (V n)),
      (∀ l ∈ L, l ≠ [] ∧ G.AdjChain l) →
      (∀ i (hi : i + 1 < L.length),
        ∀ u v, lastOpt (L[i]'(by omega)) = some u → firstOpt (L[i + 1]'hi) = some v → G.adj u v) →
      G.AdjChain (concatLists L)
  | [], _, _ => trivial
  | [l], hmem, _ => by simpa [concatLists] using (hmem l List.mem_cons_self).2
  | l₁ :: l₂ :: ls, hmem, hlink => by
    have hl₁ := hmem l₁ List.mem_cons_self
    have htail : G.AdjChain (concatLists (l₂ :: ls)) :=
      adjChain_concatLists_aux G (l₂ :: ls) (fun s hs => hmem s (List.mem_cons_of_mem l₁ hs))
        (fun i hi u v hu hv => hlink (i + 1) (Nat.succ_lt_succ hi) u v hu hv)
    have hc_ne : concatLists (l₂ :: ls) ≠ [] := by
      have hl₂ := (hmem l₂ (List.mem_cons_of_mem l₁ List.mem_cons_self)).1
      cases l₂ with
      | nil => exact False.elim (hl₂ rfl)
      | cons y ys => simp [concatLists]
    have hfst_tail : firstOpt (concatLists (l₂ :: ls)) = firstOpt l₂ :=
      firstOpt_concatLists_nonempty (l₂ :: ls) (by simp)
        (fun s hs => (hmem s (List.mem_cons_of_mem l₁ hs)).1)
    rw [concatLists]
    refine G.adjChain_append_link l₁ (concatLists (l₂ :: ls)) hl₁.1 hc_ne hl₁.2 htail ?_
    intro u v hu hv
    rw [hfst_tail] at hv
    exact hlink 0 (by simp) u v hu hv

/-- Core simple-cycle router: constructs a genuine `SimpleCycle` routing through a duplicate-free list
`zs` (`3 ≤ zs.length`) across pairwise disjoint connected subgraphs `Ds : Fin zs.length → V n → Prop`
disjoint from `zs`, certifying exact vertex balance of `V(C) ∩ Ds 0`. -/
theorem build_routed_simple_cycle (G : BipGraph n) (zs : List (V n))
    (hk : 3 ≤ zs.length) (hzn : zs.Nodup)
    (Ds : Fin zs.length → V n → Prop)
    (hD_conn : ∀ j : Fin zs.length, G.ConnectedIn (Ds j))
    (hD_disj : ∀ i j : Fin zs.length, i ≠ j → ∀ x, Ds i x → ¬ Ds j x)
    (hD_notZ : ∀ j : Fin zs.length, ∀ x, x ∈ zs → ¬ Ds j x)
    (hD_adj : ∀ j : Fin zs.length,
      (∃ u, Ds j u ∧ G.adj (zs[j.1]'j.2) u) ∧
      (∃ v, Ds j v ∧ G.adj v (zs[(j.1 + 1) % zs.length]'(Nat.mod_lt _ (by omega))))) :
    ∃ C : G.SimpleCycle,
      (∀ z ∈ zs, z ∈ C.verts) ∧
      2 * zs.length ≤ C.verts.length ∧
      (∀ j : Fin zs.length, ∃ q : List (V n),
        G.IsSimplePathIn (Ds j) q
          (Classical.choose (hD_adj j).1)
          (Classical.choose (hD_adj j).2) ∧
        (∀ x, Ds j x → (x ∈ C.verts ↔ x ∈ q)) ∧
        (G.adj (zs[j.1]'j.2) (Classical.choose (hD_adj j).1)) ∧
        (G.adj (Classical.choose (hD_adj j).2) (zs[(j.1 + 1) % zs.length]'(Nat.mod_lt _ (by omega))))) := by
  let uOf : Fin zs.length → V n := fun j => Classical.choose (hD_adj j).1
  let vOf : Fin zs.length → V n := fun j => Classical.choose (hD_adj j).2
  have hu_spec : ∀ j, Ds j (uOf j) ∧ G.adj (zs[j.1]'j.2) (uOf j) :=
    fun j => Classical.choose_spec (hD_adj j).1
  have hv_spec : ∀ j, Ds j (vOf j) ∧ G.adj (vOf j) (zs[(j.1 + 1) % zs.length]'(Nat.mod_lt _ (by omega))) :=
    fun j => Classical.choose_spec (hD_adj j).2
  have hpath : ∀ j : Fin zs.length,
      { q : List (V n) // G.IsSimplePathIn (Ds j) q (uOf j) (vOf j) } := fun j =>
    Classical.indefiniteDescription _ (G.exists_simple_path_of_reachIn
      ((hD_conn j).2 (uOf j) (vOf j) (hu_spec j).1 (hv_spec j).1))
  let seg : Fin zs.length → List (V n) := fun j => (zs[j.1]'j.2) :: (hpath j).1
  let L : List (List (V n)) := (List.finRange zs.length).map seg
  have hL_len : L.length = zs.length := by simp [L, List.length_map, List.length_finRange]
  have hL_get : ∀ i (hi : i < L.length),
      L[i]'hi = seg ⟨i, by rw [hL_len] at hi; exact hi⟩ := by
    intro i hi
    simp [L]
  have hseg_nodup : ∀ j : Fin zs.length, (seg j).Nodup := by
    intro j
    have hsp := (hpath j).2
    refine List.nodup_cons.mpr ⟨?_, hsp.nodup⟩
    intro hmem
    exact hD_notZ j (zs[j.1]'j.2) (List.getElem_mem j.2) (hsp.mem _ hmem)
  have hseg_disj : ∀ i j : Fin zs.length, i ≠ j → ∀ x, x ∈ seg i → x ∉ seg j := by
    intro i j hij x hxi hxj
    rw [List.mem_cons] at hxi hxj
    rcases hxi with rfl | hqi <;> rcases hxj with hxz | hqj
    · have heq := nodup_getElem_inj hzn i.2 j.2 hxz
      exact hij (Fin.ext heq)
    · exact hD_notZ j _ (List.getElem_mem i.2) ((hpath j).2.mem _ hqj)
    · rw [hxz] at hqi
      exact hD_notZ i _ (List.getElem_mem j.2) ((hpath i).2.mem _ hqi)
    · exact hD_disj i j hij x ((hpath i).2.mem _ hqi) ((hpath j).2.mem _ hqj)
  let verts := concatLists L
  have hverts_nodup : verts.Nodup := by
    apply nodup_concatLists_aux L
    · intro s hs
      rw [List.mem_map] at hs
      rcases hs with ⟨j, _, rfl⟩
      exact hseg_nodup j
    · intro i j hi hj hne x hxi hxj
      rw [hL_get i hi] at hxi
      rw [hL_get j hj] at hxj
      exact hseg_disj ⟨i, by rw [hL_len] at hi; exact hi⟩ ⟨j, by rw [hL_len] at hj; exact hj⟩
        (fun h => hne (Fin.ext_iff.mp h)) x hxi hxj
  have hseg_chain : ∀ j : Fin zs.length, seg j ≠ [] ∧ G.AdjChain (seg j) := by
    intro j
    have hsp := (hpath j).2
    refine ⟨by simp [seg], ?_⟩
    cases hq : (hpath j).1 with
    | nil => exact False.elim (hsp.ne_nil hq)
    | cons u0 us =>
      have hu0 : u0 = uOf j := by
        have hf := hsp.first
        rw [hq] at hf
        exact Option.some.inj hf
      subst hu0
      have hc := hsp.chain
      rw [hq] at hc
      dsimp only [seg]
      rw [hq]
      exact ⟨(hu_spec j).2, hc⟩
  have hseg_last : ∀ j : Fin zs.length, lastOpt (seg j) = some (vOf j) := by
    intro j
    have hsp := (hpath j).2
    dsimp only [seg]
    rw [lastOpt_cons_ne_nil _ _ hsp.ne_nil]
    exact hsp.last
  have hverts_chain : G.AdjChain verts := by
    apply adjChain_concatLists_aux G L
    · intro s hs
      rw [List.mem_map] at hs
      rcases hs with ⟨j, _, rfl⟩
      exact hseg_chain j
    · intro i hi u v hu hv
      rw [hL_get i (by omega)] at hu
      rw [hL_get (i + 1) hi] at hv
      have hu_eq : u = vOf ⟨i, by rw [hL_len] at hi; omega⟩ :=
        Option.some.inj (hu.symm.trans (hseg_last _))
      have hmod : (i + 1) % zs.length = i + 1 := Nat.mod_eq_of_lt (by rw [hL_len] at hi; exact hi)
      have hv_eq : v = zs[(i + 1) % zs.length]'(Nat.mod_lt _ (by omega)) := by
        have hf : firstOpt (seg ⟨i + 1, by rw [hL_len] at hi; exact hi⟩) =
            some (zs[i + 1]'(by rw [hL_len] at hi; exact hi)) := rfl
        rw [hv] at hf
        have h1 := Option.some.inj hf
        rw [h1]
        congr 1
        exact hmod.symm
      rw [hu_eq, hv_eq]
      exact (hv_spec ⟨i, by rw [hL_len] at hi; omega⟩).2
  have hL_ne : L ≠ [] := by
    intro h0
    have hlen0 : L.length = 0 := congrArg List.length h0
    omega
  have hverts_len_ge : 2 * zs.length ≤ verts.length := by
    have hsum : ∀ (K : List (Fin zs.length)),
        2 * K.length ≤ (concatLists (K.map seg)).length := by
      intro K
      induction K with
      | nil => simp [concatLists]
      | cons j js ih =>
        rw [List.map_cons, concatLists, List.length_append, List.length_cons]
        have hq : 1 ≤ ((hpath j).1).length := by
          cases h : (hpath j).1
          · exact False.elim ((hpath j).2.ne_nil h)
          · simp
        have hs2 : 2 ≤ (seg j).length := by simp [seg]; omega
        omega
    have hfin := hsum (List.finRange zs.length)
    rw [List.length_finRange] at hfin
    exact hfin
  have hverts_ne : verts ≠ [] := by
    intro h0
    have hlen0 : verts.length = 0 := congrArg List.length h0
    omega
  have hfirst_get0 : ∀ (l : List (V n)) (h : l ≠ []),
      firstOpt l = some (l[0]'(by cases l <;> simp_all)) := by
    intro l h; cases l with | nil => exact False.elim (h rfl) | cons x xs => rfl
  have hlast_getLast : ∀ (l : List (V n)) (h : l ≠ []),
      lastOpt l = some (l[l.length - 1]'(by cases l <;> simp_all)) := by
    intro l h
    induction l with
    | nil => exact False.elim (h rfl)
    | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys =>
        rw [lastOpt_cons_ne_nil x (y :: ys) (by simp), ih (by simp)]
        rfl
  have hverts_wrap : G.adj (verts[verts.length - 1]'(by omega)) (verts[0]'(by omega)) := by
    have hfst : firstOpt verts = some (verts[0]'(by omega)) := hfirst_get0 verts hverts_ne
    have hlst : lastOpt verts = some (verts[verts.length - 1]'(by omega)) := hlast_getLast verts hverts_ne
    have hfst2 : firstOpt verts = firstOpt (L[0]'(by rw [hL_len]; omega)) :=
      firstOpt_concatLists_nonempty L hL_ne (fun s hs => by
        rw [List.mem_map] at hs; rcases hs with ⟨j, _, rfl⟩; exact (hseg_chain j).1)
    have hlst2 : lastOpt verts = lastOpt (L[L.length - 1]'(by rw [hL_len]; omega)) :=
      lastOpt_concatLists_nonempty L hL_ne (fun s hs => by
        rw [List.mem_map] at hs; rcases hs with ⟨j, _, rfl⟩; exact (hseg_chain j).1)
    rw [hL_get 0 (by rw [hL_len]; omega)] at hfst2
    rw [hL_get (L.length - 1) (by rw [hL_len]; omega)] at hlst2
    have hv0 : verts[0]'(by omega) = zs[0]'(by omega) :=
      Option.some.inj (hfst.symm.trans hfst2)
    have hvk : verts[verts.length - 1]'(by omega) = vOf ⟨zs.length - 1, by omega⟩ := by
      have hk_eq : (⟨L.length - 1, by rw [hL_len]; omega⟩ : Fin zs.length) =
          ⟨zs.length - 1, by omega⟩ := by
        ext; exact congrArg (· - 1) hL_len
      rw [hk_eq] at hlst2
      exact Option.some.inj (hlst.symm.trans (hlst2.trans (hseg_last _)))
    rw [hvk, hv0]
    have hmod_last : ((zs.length - 1) + 1) % zs.length = 0 := by
      have : (zs.length - 1) + 1 = zs.length := by omega
      rw [this, Nat.mod_self]
    have hspec := (hv_spec ⟨zs.length - 1, by omega⟩).2
    simpa [hmod_last] using hspec
  let C := G.simpleCycleOfChain verts (by omega) hverts_nodup hverts_chain hverts_wrap
  refine ⟨C, ?_, hverts_len_ge, ?_⟩
  · intro z hz
    rcases List.mem_iff_getElem.mp hz with ⟨j, hj, rfl⟩
    change zs[j]'hj ∈ verts
    rw [mem_concatLists]
    refine ⟨seg ⟨j, hj⟩, List.mem_map_of_mem (List.mem_finRange ⟨j, hj⟩), List.mem_cons_self⟩
  · intro j
    refine ⟨(hpath j).1, (hpath j).2, ?_, (hu_spec j).2, (hv_spec j).2⟩
    intro x hxDj
    constructor
    · intro hxC
      change x ∈ verts at hxC
      rw [mem_concatLists] at hxC
      rcases hxC with ⟨s, hs, hxs⟩
      rw [List.mem_map] at hs
      rcases hs with ⟨i, _, rfl⟩
      rw [List.mem_cons] at hxs
      rcases hxs with rfl | hqi
      · exact False.elim (hD_notZ j _ (List.getElem_mem i.2) hxDj)
      · by_cases hij : i = j
        · subst hij; exact hqi
        · exact False.elim (hD_disj j i (Ne.symm hij) x hxDj ((hpath i).2.mem _ hqi))
    · intro hxq
      change x ∈ verts
      rw [mem_concatLists]
      exact ⟨seg j, List.mem_map_of_mem (List.mem_finRange j), List.mem_cons_of_mem _ hxq⟩

/-- In a cycle-conformal bipartite graph, any separator `W` (`3 ≤ |W|`) with `2 ≤ |W ∩ A|` and
`|W|` disjoint connected components `D_1, ..., D_k` where `W` touches every `D_j` and `N_G(D_1) ⊆ W`
forces `|D_1 ∩ A| + 1 = |D_1 ∩ B|` (because routing the Parity-Swap Cycle removes `1` more `B`-vertex
than `A`-vertex from `D_1` while isolating `D_1 \ V(C)`!). -/
theorem conformal_separator_balance_of_two_A (G : BipGraph n)
    (hconf : G.IsCycleConformal)
    (W : V n → Prop)
    (hWA : 2 ≤ cardFin n (fun a => W (.inl a)))
    (hW_ge3 : 3 ≤ cardV n W)
    (Ds : Fin (cardV n W) → V n → Prop)
    (hD_conn : ∀ j, G.ConnectedIn (Ds j))
    (hD_disj : ∀ i j, i ≠ j → ∀ x, Ds i x → ¬ Ds j x)
    (hD_disjW : ∀ j, ∀ x, W x → ¬ Ds j x)
    (hD_adj : ∀ j w, W w → ∃ u, Ds j u ∧ G.adj w u)
    (hD0_iso : ∀ x y, Ds ⟨0, by omega⟩ x → G.adj x y → Ds ⟨0, by omega⟩ y ∨ W y) :
    cardFin n (fun a => Ds ⟨0, by omega⟩ (.inl a)) + 1 =
      cardFin n (fun b => Ds ⟨0, by omega⟩ (.inr b)) := by
  let lA := (listOfPred (List.finRange n) (fun a => W (.inl a))).map (Sum.inl : Fin n → V n)
  let lB := (listOfPred (List.finRange n) (fun b => W (.inr b))).map (Sum.inr : Fin n → V n)
  let zs : List (V n) := lA ++ lB
  have hlA_len : lA.length = cardFin n (fun a => W (.inl a)) := by
    simp [lA, List.length_map, length_listOfPred, cardFin]
  have hlB_len : lB.length = cardFin n (fun b => W (.inr b)) := by
    simp [lB, List.length_map, length_listOfPred, cardFin]
  have hzs_len : zs.length = cardV n W := by
    simp only [zs, List.length_append, hlA_len, hlB_len, cardV_eq_add]
  have hzs_nodup : zs.Nodup := by
    have h1 : lA.Nodup := list_nodup_map (Sum.inl : Fin n → V n) (fun _ _ h => Sum.inl.inj h)
      (nodup_listOfPred (List.nodup_finRange n) _)
    have h2 : lB.Nodup := list_nodup_map (Sum.inr : Fin n → V n) (fun _ _ h => Sum.inr.inj h)
      (nodup_listOfPred (List.nodup_finRange n) _)
    rw [List.nodup_append]
    refine ⟨h1, h2, ?_⟩
    intro x hx y hy hxy
    rw [List.mem_map] at hx hy
    rcases hx with ⟨a, _, rfl⟩
    rcases hy with ⟨b, _, rfl⟩
    exact Sum.inl_ne_inr hxy
  have hzs_mem : ∀ x, x ∈ zs ↔ W x := by
    intro x
    simp only [zs, lA, lB, List.mem_append, List.mem_map]
    cases x with
    | inl a =>
      constructor
      · rintro (⟨a', ha', heq⟩ | ⟨b', _, heq⟩)
        · cases heq; exact (mem_listOfPred.mp ha').2
        · exact absurd heq Sum.inr_ne_inl
      · intro hW; exact Or.inl ⟨a, mem_listOfPred.mpr ⟨List.mem_finRange a, hW⟩, rfl⟩
    | inr b =>
      constructor
      · rintro (⟨a', _, heq⟩ | ⟨b', hb', heq⟩)
        · exact absurd heq Sum.inl_ne_inr
        · cases heq; exact (mem_listOfPred.mp hb').2
      · intro hW; exact Or.inr ⟨b, mem_listOfPred.mpr ⟨List.mem_finRange b, hW⟩, rfl⟩
  let Ds' : Fin zs.length → V n → Prop := fun j => Ds ⟨j.1, by rw [← hzs_len]; exact j.2⟩
  have hD'_adj : ∀ j : Fin zs.length,
      (∃ u, Ds' j u ∧ G.adj (zs[j.1]'j.2) u) ∧
      (∃ v, Ds' j v ∧ G.adj v (zs[(j.1 + 1) % zs.length]'(Nat.mod_lt _ (by omega)))) := by
    intro j
    constructor
    · exact hD_adj _ (zs[j.1]'j.2) ((hzs_mem _).mp (List.getElem_mem j.2))
    · rcases hD_adj _ (zs[(j.1 + 1) % zs.length]'(Nat.mod_lt _ (by omega)))
        ((hzs_mem _).mp (List.getElem_mem (Nat.mod_lt _ (by omega)))) with ⟨v, hvD, hadj⟩
      exact ⟨v, hvD, G.adj_symm hadj⟩
  rcases G.build_routed_simple_cycle zs (by omega : 3 ≤ zs.length) hzs_nodup Ds'
    (fun j => hD_conn _)
    (fun i j hij x => hD_disj ⟨i.1, by rw [← hzs_len]; exact i.2⟩
      ⟨j.1, by rw [← hzs_len]; exact j.2⟩
      (fun h => hij (Fin.ext (congrArg (Fin.val : Fin (cardV n W) → Nat) h))) x)
    (fun j x hx => hD_disjW _ x ((hzs_mem x).mp hx))
    hD'_adj with ⟨C, hCW, _, hroute⟩
  have hC_covers_W : ∀ w, W w → w ∈ C.verts := fun w hw => hCW w ((hzs_mem w).mpr hw)
  let j0 : Fin zs.length := ⟨0, by omega⟩
  rcases hroute j0 with ⟨q, hq_sp, hq_iff, hadj0, hadj1⟩
  have hz0_in_A : isPartA (zs[0]'(by omega)) := by
    have hl0 : lA.length ≥ 2 := by omega
    have hget : zs[0]'(by omega) = lA[0]'(by omega) := List.getElem_append_left (by omega)
    rw [hget]
    have hmem0 : lA[0]'(by omega) ∈ lA := List.getElem_mem (by omega)
    rcases List.mem_map.mp hmem0 with ⟨a, _, ha⟩
    rw [← ha]; trivial
  have hz1_in_A : isPartA (zs[(0 + 1) % zs.length]'(Nat.mod_lt _ (by omega))) := by
    have hl1 : lA.length ≥ 2 := by omega
    have hmod1 : (0 + 1) % zs.length = 1 := Nat.mod_eq_of_lt (by omega)
    have hget : zs[(0 + 1) % zs.length]'(Nat.mod_lt _ (by omega)) = lA[1]'(by omega) := by
      have hlt1 : 1 < lA.length := by omega
      have h := List.getElem_append_left (bs := lB) hlt1 (h' := by simp [List.length_append]; omega)
      have hmod_ab : (0 + 1) % (lA.length + lB.length) = 1 := Nat.mod_eq_of_lt (by omega)
      simp only [zs, List.length_append, hmod_ab]
      exact h
    rw [hget]
    have hmem1 : lA[1]'(by omega) ∈ lA := List.getElem_mem (by omega)
    rcases List.mem_map.mp hmem1 with ⟨a, _, ha⟩
    rw [← ha]; trivial
  have hu_in_B : isPartB (Classical.choose (hD'_adj j0).1) :=
    (isPartB_iff_not_isPartA _).mpr ((G.adj_flips_partA hadj0).mp hz0_in_A)
  have hv_in_B : isPartB (Classical.choose (hD'_adj j0).2) :=
    (isPartB_iff_not_isPartA _).mpr ((G.adj_flips_partA (G.adj_symm hadj1)).mp hz1_in_A)
  have hbal_q := (G.adjChain_balance q hq_sp.ne_nil hq_sp.chain _ _ hq_sp.first hq_sp.last).2.1
    ⟨hu_in_B, hv_in_B⟩
  have hqA_eq : listCard q isPartA = cardFin n (fun a => Ds ⟨0, by omega⟩ (.inl a) ∧ (.inl a) ∈ C.verts) := by
    rw [listCard_sub_cardV hq_sp.nodup isPartA, cardV_eq_add]
    have hzB : cardFin n (fun b => (Sum.inr b ∈ q ∧ isPartA (.inr b))) = 0 :=
      cardFin_eq_zero_iff.mpr (fun b h => h.2)
    rw [hzB, Nat.add_zero]
    apply cardFin_congr
    intro a
    constructor
    · rintro ⟨haq, _⟩
      have haD := hq_sp.mem (.inl a) haq
      exact ⟨haD, (hq_iff (.inl a) haD).mpr haq⟩
    · rintro ⟨haD, haC⟩
      exact ⟨(hq_iff (.inl a) haD).mp haC, trivial⟩
  have hqB_eq : listCard q isPartB = cardFin n (fun b => Ds ⟨0, by omega⟩ (.inr b) ∧ (.inr b) ∈ C.verts) := by
    rw [listCard_sub_cardV hq_sp.nodup isPartB, cardV_eq_add]
    have hzA : cardFin n (fun a => (Sum.inl a ∈ q ∧ isPartB (.inl a))) = 0 :=
      cardFin_eq_zero_iff.mpr (fun a h => h.2)
    rw [hzA, Nat.zero_add]
    apply cardFin_congr
    intro b
    constructor
    · rintro ⟨hbq, _⟩
      have hbD := hq_sp.mem (.inr b) hbq
      exact ⟨hbD, (hq_iff (.inr b) hbD).mpr hbq⟩
    · rintro ⟨hbD, hbC⟩
      exact ⟨(hq_iff (.inr b) hbD).mp hbC, trivial⟩
  rcases hconf C with ⟨pm⟩
  let Drem : V n → Prop := fun x => Ds ⟨0, by omega⟩ x ∧ x ∉ C.verts
  have hDR : ∀ x, Drem x → x ∉ C.verts := fun _ hx => hx.2
  have hclosedA : ∀ a b, Drem (.inl a) → (.inr b) ∉ C.verts → G.adjAB a b → Drem (.inr b) := by
    intro a b ⟨haD, _⟩ hbnC hadj
    rcases hD0_iso (.inl a) (.inr b) haD hadj with hbD | hbW
    · exact ⟨hbD, hbnC⟩
    · exact False.elim (hbnC (hC_covers_W (.inr b) hbW))
  have hclosedB : ∀ b a, Drem (.inr b) → (.inl a) ∉ C.verts → G.adjAB a b → Drem (.inl a) := by
    intro b a ⟨hbD, _⟩ hanC hadj
    rcases hD0_iso (.inr b) (.inl a) hbD (G.adj_symm hadj) with haD | haW
    · exact ⟨haD, hanC⟩
    · exact False.elim (hanC (hC_covers_W (.inl a) haW))
  have hleA := G.no_pm_of_isolated_imbalance_A pm hDR hclosedA
  have hleB := G.no_pm_of_isolated_imbalance_B pm hDR hclosedB
  have hspA := cardFin_add_compl (fun a => Ds ⟨0, by omega⟩ (.inl a)) (fun a => (.inl a) ∈ C.verts)
  have hspB := cardFin_add_compl (fun b => Ds ⟨0, by omega⟩ (.inr b)) (fun b => (.inr b) ∈ C.verts)
  dsimp only [Drem] at hleA hleB
  omega

/-- Symmetric side-`B` version via `G.flip`: if `2 ≤ |W ∩ B|` and `3 ≤ |W|`, then `|D₁ ∩ B| + 1 = |D₁ ∩ A|`. -/
theorem conformal_separator_balance_of_two_B (G : BipGraph n)
    (hconf : G.IsCycleConformal)
    (W : V n → Prop)
    (hWB : 2 ≤ cardFin n (fun b => W (.inr b)))
    (hW_ge3 : 3 ≤ cardV n W)
    (Ds : Fin (cardV n W) → V n → Prop)
    (hD_conn : ∀ j, G.ConnectedIn (Ds j))
    (hD_disj : ∀ i j, i ≠ j → ∀ x, Ds i x → ¬ Ds j x)
    (hD_disjW : ∀ j, ∀ x, W x → ¬ Ds j x)
    (hD_adj : ∀ j w, W w → ∃ u, Ds j u ∧ G.adj w u)
    (hD0_iso : ∀ x y, Ds ⟨0, by omega⟩ x → G.adj x y → Ds ⟨0, by omega⟩ y ∨ W y) :
    cardFin n (fun b => Ds ⟨0, by omega⟩ (.inr b)) + 1 =
      cardFin n (fun a => Ds ⟨0, by omega⟩ (.inl a)) := by
  have hconf' : G.flip.IsCycleConformal := by
    intro C
    let C' : G.SimpleCycle := {
      verts := C.verts.map flipV
      len_ge := by simp [List.length_map]; exact C.len_ge
      nodup := list_nodup_map flipV (fun _ _ => flipV_inj) C.nodup
      edges := fun i => by
        have hlen_eq : (C.verts.map flipV).length = C.verts.length := List.length_map _
        have hi : i.1 < C.verts.length := by rw [← hlen_eq]; exact i.2
        have hm := C.edges ⟨i.1, hi⟩
        have hl : (C.verts.map flipV)[i.1]'i.2 = flipV (C.verts[i.1]'hi) := List.getElem_map _
        have hn : (C.verts.map flipV)[(i.1 + 1) % (C.verts.map flipV).length]'(Nat.mod_lt _ (by omega)) =
            flipV (C.verts[(i.1 + 1) % C.verts.length]'(Nat.mod_lt _ (by omega))) := by
          simp only [List.getElem_map]
          congr 1; simp [hlen_eq]
        rw [hl, hn]
        exact (G.adj_flip_iff _ _).mp hm
    }
    rcases hconf C' with ⟨pm⟩
    let R := fun x => ¬ x ∈ C.verts
    have hflip_R : ∀ x, R x ↔ VInPart (fun a => ¬ (.inl a) ∈ C'.verts)
        (fun b => ¬ (.inr b) ∈ C'.verts) (flipV x) := by
      intro x
      cases x with
      | inl a =>
        simp only [R, flipV, VInPart, C', List.mem_map]
        constructor
        · intro h ⟨y, hy, hyeq⟩
          cases y <;> cases hyeq
          exact h hy
        · intro h ha; exact h ⟨.inl a, ha, rfl⟩
      | inr b =>
        simp only [R, flipV, VInPart, C', List.mem_map]
        constructor
        · intro h ⟨y, hy, hyeq⟩
          cases y <;> cases hyeq
          exact h hy
        · intro h hb; exact h ⟨.inr b, hb, rfl⟩
    have hpm_v : G.PerfectMatchingOut (VInPart (fun a => ¬ (.inl a) ∈ C'.verts)
        (fun b => ¬ (.inr b) ∈ C'.verts)) :=
      ⟨pm.mate, fun a ha => pm.adj a ha, fun a1 a2 h1 h2 => pm.inj a1 a2 h1 h2, fun b hb => pm.surj b hb⟩
    have hflip_pm := G.perfectMatchingOutFlip hpm_v
    refine ⟨{
      mate := hflip_pm.mate
      adj := fun a ha => by
        have h1 : VInPart (fun b => ¬ (.inr b) ∈ C'.verts)
            (fun a => ¬ (.inl a) ∈ C'.verts) (.inl a) := (hflip_R (.inl a)).mp ha
        have hp := hflip_pm.adj a h1
        exact ⟨(hflip_R (.inr (hflip_pm.mate a))).mpr hp.1, hp.2⟩
      inj := fun a1 a2 h1 h2 =>
        hflip_pm.inj a1 a2 ((hflip_R (.inl a1)).mp h1) ((hflip_R (.inl a2)).mp h2)
      surj := fun b hb => by
        rcases hflip_pm.surj b ((hflip_R (.inr b)).mp hb) with ⟨a, ha, hmate⟩
        exact ⟨a, (hflip_R (.inl a)).mpr ha, hmate⟩
    }⟩
  let W' : V n → Prop := fun z => W (flipV z)
  have hWA' : 2 ≤ cardFin n (fun a => W' (.inl a)) := hWB
  have hW_card : cardV n W' = cardV n W := cardV_flip W
  let Ds' : Fin (cardV n W') → V n → Prop :=
    fun j z => Ds ⟨j.1, by rw [← hW_card]; exact j.2⟩ (flipV z)
  have hD'_conn : ∀ j : Fin (cardV n W'), G.flip.ConnectedIn (Ds' j) := by
    intro j
    exact G.connectedIn_flip (hD_conn ⟨j.1, by rw [← hW_card]; exact j.2⟩)
  have hres := G.flip.conformal_separator_balance_of_two_A hconf' W' hWA' (by omega) Ds'
    hD'_conn
    (fun i j hij x hx1 hx2 => hD_disj ⟨i.1, by rw [← hW_card]; exact i.2⟩
      ⟨j.1, by rw [← hW_card]; exact j.2⟩
      (fun h => hij (Fin.ext (congrArg (Fin.val : Fin (cardV n W) → Nat) h))) (flipV x) hx1 hx2)
    (fun j x hx => hD_disjW _ (flipV x) hx)
    (fun j w hw => by
      rcases hD_adj _ (flipV w) hw with ⟨u, huD, hadj⟩
      exact ⟨flipV u, by simpa [Ds'] using huD, by rw [adj_flip_iff, flipV_invol]; exact hadj⟩)
    (fun x y hx hadj => by
      rw [adj_flip_iff] at hadj
      exact hD0_iso (flipV x) (flipV y) hx hadj)
  simpa [Ds', flipV] using hres

/-- **Lemma 6.4 (Parity-Swap Cycle Obstruction)**:
Any separator `W = W_A ⊔ W_B` (`|W_A| ≥ 2`, `|W_B| ≥ 2`) with `|W|` pairwise disjoint connected
subgraphs `D_1, ..., D_k` where every `w ∈ W` has a neighbor in every `D_j` and `D_1` is balanced
with `N_G(D_1) ⊆ W` yields a simple cycle `C ⊇ W` isolating an odd remnant `D_1 \ V(C)` of
imbalance `+1`, refuting cycle-conformality. -/
theorem lemma_6_4_parity_swap_obstruction (G : BipGraph n)
    (W : V n → Prop)
    (hWA : 2 ≤ cardFin n (fun a => W (.inl a)))
    (hWB : 2 ≤ cardFin n (fun b => W (.inr b)))
    (Ds : Fin (cardV n W) → V n → Prop)
    (hD_conn : ∀ j, G.ConnectedIn (Ds j))
    (hD_disj : ∀ i j, i ≠ j → ∀ x, Ds i x → ¬ Ds j x)
    (hD_disjW : ∀ j, ∀ x, W x → ¬ Ds j x)
    (hD_adj : ∀ j w, W w → ∃ u, Ds j u ∧ G.adj w u)
    (hD0_bal : cardFin n (fun a => Ds ⟨0, by rw [cardV_eq_add]; omega⟩ (.inl a)) =
               cardFin n (fun b => Ds ⟨0, by rw [cardV_eq_add]; omega⟩ (.inr b)))
    (hD0_iso : ∀ x y, Ds ⟨0, by rw [cardV_eq_add]; omega⟩ x → G.adj x y →
               Ds ⟨0, by rw [cardV_eq_add]; omega⟩ y ∨ W y) :
    ¬ G.IsCycleConformal := by
  intro hconf
  have hW_ge3 : 3 ≤ cardV n W := by rw [cardV_eq_add]; omega
  have h1 := G.conformal_separator_balance_of_two_A hconf W hWA hW_ge3 Ds hD_conn hD_disj hD_disjW hD_adj hD0_iso
  omega

/-- Full `(2, 2)` Parity-Swap contradiction without needing `D_0` balanced! -/
theorem parity_swap_no_full_two_two (G : BipGraph n)
    (hconf : G.IsCycleConformal)
    (W : V n → Prop)
    (hWA : 2 ≤ cardFin n (fun a => W (.inl a)))
    (hWB : 2 ≤ cardFin n (fun b => W (.inr b)))
    (Ds : Fin (cardV n W) → V n → Prop)
    (hD_conn : ∀ j, G.ConnectedIn (Ds j))
    (hD_disj : ∀ i j, i ≠ j → ∀ x, Ds i x → ¬ Ds j x)
    (hD_disjW : ∀ j, ∀ x, W x → ¬ Ds j x)
    (hD_adj : ∀ j w, W w → ∃ u, Ds j u ∧ G.adj w u)
    (hD0_iso : ∀ x y, Ds ⟨0, by rw [cardV_eq_add]; omega⟩ x → G.adj x y →
               Ds ⟨0, by rw [cardV_eq_add]; omega⟩ y ∨ W y) : False := by
  have hW_ge3 : 3 ≤ cardV n W := by rw [cardV_eq_add]; omega
  have h1 := G.conformal_separator_balance_of_two_A hconf W hWA hW_ge3 Ds hD_conn hD_disj hD_disjW hD_adj hD0_iso
  have h2 := G.conformal_separator_balance_of_two_B hconf W hWB hW_ge3 Ds hD_conn hD_disj hD_disjW hD_adj hD0_iso
  omega

/-- Single-sided Parity-Swap Balance Obstruction when `2 ≤ |W ∩ A|`, `3 ≤ |W|`, and `|D_0 ∩ B| ≤ |D_0 ∩ A|`. -/
theorem parity_swap_no_two_A_nonneg (G : BipGraph n)
    (hconf : G.IsCycleConformal)
    (W : V n → Prop)
    (hWA : 2 ≤ cardFin n (fun a => W (.inl a)))
    (hW_ge3 : 3 ≤ cardV n W)
    (Ds : Fin (cardV n W) → V n → Prop)
    (hD_conn : ∀ j, G.ConnectedIn (Ds j))
    (hD_disj : ∀ i j, i ≠ j → ∀ x, Ds i x → ¬ Ds j x)
    (hD_disjW : ∀ j, ∀ x, W x → ¬ Ds j x)
    (hD_adj : ∀ j w, W w → ∃ u, Ds j u ∧ G.adj w u)
    (hD0_iso : ∀ x y, Ds ⟨0, by omega⟩ x → G.adj x y → Ds ⟨0, by omega⟩ y ∨ W y)
    (hD0_le : cardFin n (fun b => Ds ⟨0, by omega⟩ (.inr b)) ≤
              cardFin n (fun a => Ds ⟨0, by omega⟩ (.inl a))) : False := by
  have h1 := G.conformal_separator_balance_of_two_A hconf W hWA hW_ge3 Ds hD_conn hD_disj hD_disjW hD_adj hD0_iso
  omega

theorem parity_swap_no_two_B_nonpos (G : BipGraph n)
    (hconf : G.IsCycleConformal)
    (W : V n → Prop)
    (hWB : 2 ≤ cardFin n (fun b => W (.inr b)))
    (hW_ge3 : 3 ≤ cardV n W)
    (Ds : Fin (cardV n W) → V n → Prop)
    (hD_conn : ∀ j, G.ConnectedIn (Ds j))
    (hD_disj : ∀ i j, i ≠ j → ∀ x, Ds i x → ¬ Ds j x)
    (hD_disjW : ∀ j, ∀ x, W x → ¬ Ds j x)
    (hD_adj : ∀ j w, W w → ∃ u, Ds j u ∧ G.adj w u)
    (hD0_iso : ∀ x y, Ds ⟨0, by omega⟩ x → G.adj x y → Ds ⟨0, by omega⟩ y ∨ W y)
    (hD0_ge : cardFin n (fun a => Ds ⟨0, by omega⟩ (.inl a)) ≤
              cardFin n (fun b => Ds ⟨0, by omega⟩ (.inr b))) : False := by
  have h2 := G.conformal_separator_balance_of_two_B hconf W hWB hW_ge3 Ds hD_conn hD_disj hD_disjW hD_adj hD0_iso
  omega

/-- Mixed-orientation balance: if `3 ≤ |W|`, `1 ≤ |W ∩ A|`, and `1 ≤ |W ∩ B|`,
ordering `(a₀, b₀, ...)` puts `(B, A)` ends on `Q₁` and forces `|D₁ ∩ A| = |D₁ ∩ B|`. -/
theorem conformal_separator_balance_of_mixed_AB (G : BipGraph n)
    (hconf : G.IsCycleConformal)
    (W : V n → Prop)
    (hWA : 1 ≤ cardFin n (fun a => W (.inl a)))
    (hWB : 1 ≤ cardFin n (fun b => W (.inr b)))
    (hW_ge3 : 3 ≤ cardV n W)
    (Ds : Fin (cardV n W) → V n → Prop)
    (hD_conn : ∀ j, G.ConnectedIn (Ds j))
    (hD_disj : ∀ i j, i ≠ j → ∀ x, Ds i x → ¬ Ds j x)
    (hD_disjW : ∀ j, ∀ x, W x → ¬ Ds j x)
    (hD_adj : ∀ j w, W w → ∃ u, Ds j u ∧ G.adj w u)
    (hD0_iso : ∀ x y, Ds ⟨0, by omega⟩ x → G.adj x y → Ds ⟨0, by omega⟩ y ∨ W y) :
    cardFin n (fun a => Ds ⟨0, by omega⟩ (.inl a)) =
      cardFin n (fun b => Ds ⟨0, by omega⟩ (.inr b)) := by
  rcases cardFin_pos_iff.mp hWA with ⟨a₀, ha₀⟩
  rcases cardFin_pos_iff.mp hWB with ⟨b₀, hb₀⟩
  let lA_rest := (listOfPred (List.finRange n) (fun a => W (.inl a) ∧ a ≠ a₀)).map (Sum.inl : Fin n → V n)
  let lB_rest := (listOfPred (List.finRange n) (fun b => W (.inr b) ∧ b ≠ b₀)).map (Sum.inr : Fin n → V n)
  let zs : List (V n) := .inl a₀ :: .inr b₀ :: (lA_rest ++ lB_rest)
  have hlA_len : lA_rest.length = cardFin n (fun a => W (.inl a)) - 1 := by
    simp only [lA_rest, List.length_map, length_listOfPred]
    have hsp := cardFin_add_compl (fun a => W (.inl a)) (fun a => a = a₀)
    have h1 : cardFin n (fun a => W (.inl a) ∧ a = a₀) = 1 := by
      rw [← cardFin_singleton a₀]
      exact cardFin_congr (fun a => ⟨fun h => h.2, fun h => ⟨h ▸ ha₀, h⟩⟩)
    change cardFin n (fun x => W (.inl x) ∧ ¬ x = a₀) = cardFin n (fun a => W (.inl a)) - 1
    rw [← hsp, h1]; omega
  have hlB_len : lB_rest.length = cardFin n (fun b => W (.inr b)) - 1 := by
    simp only [lB_rest, List.length_map, length_listOfPred]
    have hsp := cardFin_add_compl (fun b => W (.inr b)) (fun b => b = b₀)
    have h1 : cardFin n (fun b => W (.inr b) ∧ b = b₀) = 1 := by
      rw [← cardFin_singleton b₀]
      exact cardFin_congr (fun b => ⟨fun h => h.2, fun h => ⟨h ▸ hb₀, h⟩⟩)
    change cardFin n (fun x => W (.inr x) ∧ ¬ x = b₀) = cardFin n (fun b => W (.inr b)) - 1
    rw [← hsp, h1]; omega
  have hzs_len : zs.length = cardV n W := by
    simp only [zs, List.length_cons, List.length_append, hlA_len, hlB_len, cardV_eq_add]
    omega
  have hzs_nodup : zs.Nodup := by
    have h1 : lA_rest.Nodup := list_nodup_map (Sum.inl : Fin n → V n) (fun _ _ h => Sum.inl.inj h)
      (nodup_listOfPred (List.nodup_finRange n) _)
    have h2 : lB_rest.Nodup := list_nodup_map (Sum.inr : Fin n → V n) (fun _ _ h => Sum.inr.inj h)
      (nodup_listOfPred (List.nodup_finRange n) _)
    have happ : (lA_rest ++ lB_rest).Nodup := by
      rw [List.nodup_append]
      refine ⟨h1, h2, ?_⟩
      intro x hx y hy hxy
      rw [List.mem_map] at hx hy
      rcases hx with ⟨a, _, rfl⟩
      rcases hy with ⟨b, _, rfl⟩
      exact Sum.inl_ne_inr hxy
    have hb_not : (.inr b₀ : V n) ∉ lA_rest ++ lB_rest := by
      intro hmem
      simp only [lA_rest, lB_rest, List.mem_append, List.mem_map] at hmem
      rcases hmem with ⟨a, _, heq⟩ | ⟨b, hb, heq⟩
      · exact Sum.inl_ne_inr heq
      · have heq' := Sum.inr.inj heq
        exact (mem_listOfPred.mp hb).2.2 heq'
    have ha_not : (.inl a₀ : V n) ∉ .inr b₀ :: (lA_rest ++ lB_rest) := by
      intro hmem
      rw [List.mem_cons] at hmem
      rcases hmem with h | h
      · exact Sum.inl_ne_inr h
      · simp only [lA_rest, lB_rest, List.mem_append, List.mem_map] at h
        rcases h with ⟨a, ha, heq⟩ | ⟨b, _, heq⟩
        · exact (mem_listOfPred.mp ha).2.2 (Sum.inl.inj heq)
        · exact Sum.inr_ne_inl heq
    exact List.nodup_cons.mpr ⟨ha_not, List.nodup_cons.mpr ⟨hb_not, happ⟩⟩
  have hzs_mem : ∀ x, x ∈ zs ↔ W x := by
    intro x
    simp only [zs, lA_rest, lB_rest, List.mem_cons, List.mem_append, List.mem_map]
    cases x with
    | inl a =>
      constructor
      · rintro (heq | heq | ⟨a', ha', heq⟩ | ⟨b', _, heq⟩)
        · cases heq; exact ha₀
        · exact absurd heq Sum.inl_ne_inr
        · cases heq; exact (mem_listOfPred.mp ha').2.1
        · exact absurd heq Sum.inr_ne_inl
      · intro hW
        by_cases ha : a = a₀
        · exact Or.inl (congrArg Sum.inl ha)
        · exact Or.inr (Or.inr (Or.inl ⟨a, mem_listOfPred.mpr ⟨List.mem_finRange a, hW, ha⟩, rfl⟩))
    | inr b =>
      constructor
      · rintro (heq | heq | ⟨a', _, heq⟩ | ⟨b', hb', heq⟩)
        · exact absurd heq Sum.inr_ne_inl
        · cases heq; exact hb₀
        · exact absurd heq Sum.inl_ne_inr
        · cases heq; exact (mem_listOfPred.mp hb').2.1
      · intro hW
        by_cases hb : b = b₀
        · exact Or.inr (Or.inl (congrArg Sum.inr hb))
        · exact Or.inr (Or.inr (Or.inr ⟨b, mem_listOfPred.mpr ⟨List.mem_finRange b, hW, hb⟩, rfl⟩))
  let Ds' : Fin zs.length → V n → Prop := fun j => Ds ⟨j.1, by rw [← hzs_len]; exact j.2⟩
  have hD'_adj : ∀ j : Fin zs.length,
      (∃ u, Ds' j u ∧ G.adj (zs[j.1]'j.2) u) ∧
      (∃ v, Ds' j v ∧ G.adj v (zs[(j.1 + 1) % zs.length]'(Nat.mod_lt _ (by omega)))) := by
    intro j
    constructor
    · exact hD_adj _ (zs[j.1]'j.2) ((hzs_mem _).mp (List.getElem_mem j.2))
    · rcases hD_adj _ (zs[(j.1 + 1) % zs.length]'(Nat.mod_lt _ (by omega)))
        ((hzs_mem _).mp (List.getElem_mem (Nat.mod_lt _ (by omega)))) with ⟨v, hvD, hadj⟩
      exact ⟨v, hvD, G.adj_symm hadj⟩
  rcases G.build_routed_simple_cycle zs (by omega : 3 ≤ zs.length) hzs_nodup Ds'
    (fun j => hD_conn _)
    (fun i j hij x => hD_disj ⟨i.1, by rw [← hzs_len]; exact i.2⟩
      ⟨j.1, by rw [← hzs_len]; exact j.2⟩
      (fun h => hij (Fin.ext (congrArg (Fin.val : Fin (cardV n W) → Nat) h))) x)
    (fun j x hx => hD_disjW _ x ((hzs_mem x).mp hx))
    hD'_adj with ⟨C, hCW, _, hroute⟩
  have hC_covers_W : ∀ w, W w → w ∈ C.verts := fun w hw => hCW w ((hzs_mem w).mpr hw)
  let j0 : Fin zs.length := ⟨0, by omega⟩
  rcases hroute j0 with ⟨q, hq_sp, hq_iff, hadj0, hadj1⟩
  have hz0_in_A : isPartA (zs[0]'(by omega)) := trivial
  have hz1_in_B : isPartB (zs[(0 + 1) % zs.length]'(Nat.mod_lt _ (by omega))) := by
    have hmod1 : (0 + 1) % zs.length = 1 := Nat.mod_eq_of_lt (by omega)
    have hget : zs[(0 + 1) % zs.length]'(Nat.mod_lt _ (by omega)) = .inr b₀ := by
      simp only [zs, hmod1]; rfl
    rw [hget]; trivial
  have hu_in_B : isPartB (Classical.choose (hD'_adj j0).1) :=
    (isPartB_iff_not_isPartA _).mpr ((G.adj_flips_partA hadj0).mp hz0_in_A)
  have hv_in_A : isPartA (Classical.choose (hD'_adj j0).2) :=
    (G.adj_flips_partA hadj1).mpr ((isPartB_iff_not_isPartA _).mp hz1_in_B)
  have hu_nA : ¬ isPartA (Classical.choose (hD'_adj j0).1) :=
    fun h => (isPartB_iff_not_isPartA _).mp hu_in_B h
  have hv_nB : ¬ isPartB (Classical.choose (hD'_adj j0).2) :=
    fun h => (isPartB_iff_not_isPartA _).mp h hv_in_A
  have hbal_q := (G.adjChain_balance q hq_sp.ne_nil hq_sp.chain _ _ hq_sp.first hq_sp.last).2.2
    ⟨fun h => False.elim (hu_nA h), fun h => False.elim (hv_nB h)⟩
  have hqA_eq : listCard q isPartA = cardFin n (fun a => Ds ⟨0, by omega⟩ (.inl a) ∧ (.inl a) ∈ C.verts) := by
    rw [listCard_sub_cardV hq_sp.nodup isPartA, cardV_eq_add]
    have hzB : cardFin n (fun b => (Sum.inr b ∈ q ∧ isPartA (.inr b))) = 0 :=
      cardFin_eq_zero_iff.mpr (fun b h => h.2)
    rw [hzB, Nat.add_zero]
    apply cardFin_congr
    intro a
    constructor
    · rintro ⟨haq, _⟩
      have haD := hq_sp.mem (.inl a) haq
      exact ⟨haD, (hq_iff (.inl a) haD).mpr haq⟩
    · rintro ⟨haD, haC⟩
      exact ⟨(hq_iff (.inl a) haD).mp haC, trivial⟩
  have hqB_eq : listCard q isPartB = cardFin n (fun b => Ds ⟨0, by omega⟩ (.inr b) ∧ (.inr b) ∈ C.verts) := by
    rw [listCard_sub_cardV hq_sp.nodup isPartB, cardV_eq_add]
    have hzA : cardFin n (fun a => (Sum.inl a ∈ q ∧ isPartB (.inl a))) = 0 :=
      cardFin_eq_zero_iff.mpr (fun a h => h.2)
    rw [hzA, Nat.zero_add]
    apply cardFin_congr
    intro b
    constructor
    · rintro ⟨hbq, _⟩
      have hbD := hq_sp.mem (.inr b) hbq
      exact ⟨hbD, (hq_iff (.inr b) hbD).mpr hbq⟩
    · rintro ⟨hbD, hbC⟩
      exact ⟨(hq_iff (.inr b) hbD).mp hbC, trivial⟩
  rcases hconf C with ⟨pm⟩
  let Drem : V n → Prop := fun x => Ds ⟨0, by omega⟩ x ∧ x ∉ C.verts
  have hDR : ∀ x, Drem x → x ∉ C.verts := fun _ hx => hx.2
  have hclosedA : ∀ a b, Drem (.inl a) → (.inr b) ∉ C.verts → G.adjAB a b → Drem (.inr b) := by
    intro a b ⟨haD, _⟩ hbnC hadj
    rcases hD0_iso (.inl a) (.inr b) haD hadj with hbD | hbW
    · exact ⟨hbD, hbnC⟩
    · exact False.elim (hbnC (hC_covers_W (.inr b) hbW))
  have hclosedB : ∀ b a, Drem (.inr b) → (.inl a) ∉ C.verts → G.adjAB a b → Drem (.inl a) := by
    intro b a ⟨hbD, _⟩ hanC hadj
    rcases hD0_iso (.inr b) (.inl a) hbD (G.adj_symm hadj) with haD | haW
    · exact ⟨haD, hanC⟩
    · exact False.elim (hanC (hC_covers_W (.inl a) haW))
  have hleA := G.no_pm_of_isolated_imbalance_A pm hDR hclosedA
  have hleB := G.no_pm_of_isolated_imbalance_B pm hDR hclosedB
  have hspA := cardFin_add_compl (fun a => Ds ⟨0, by omega⟩ (.inl a)) (fun a => (.inl a) ∈ C.verts)
  have hspB := cardFin_add_compl (fun b => Ds ⟨0, by omega⟩ (.inr b)) (fun b => (.inr b) ∈ C.verts)
  dsimp only [Drem] at hleA hleB
  omega

/-- Any mixed bipartite separator `W` (`|W| ≥ 3`, `|W ∩ A| ≥ 1`, `|W ∩ B| ≥ 1`) with `|W|`
disjoint connected subgraphs `D_1, ..., D_k` where `W` touches every `D_j` and `N_G(D_1) ⊆ W`
contradicts cycle-conformality. -/
theorem parity_swap_no_mixed_cut (G : BipGraph n)
    (hconf : G.IsCycleConformal)
    (W : V n → Prop)
    (hWA : 1 ≤ cardFin n (fun a => W (.inl a)))
    (hWB : 1 ≤ cardFin n (fun b => W (.inr b)))
    (hW_ge3 : 3 ≤ cardV n W)
    (Ds : Fin (cardV n W) → V n → Prop)
    (hD_conn : ∀ j, G.ConnectedIn (Ds j))
    (hD_disj : ∀ i j, i ≠ j → ∀ x, Ds i x → ¬ Ds j x)
    (hD_disjW : ∀ j, ∀ x, W x → ¬ Ds j x)
    (hD_adj : ∀ j w, W w → ∃ u, Ds j u ∧ G.adj w u)
    (hD0_iso : ∀ x y, Ds ⟨0, by omega⟩ x → G.adj x y → Ds ⟨0, by omega⟩ y ∨ W y) : False := by
  have heq := G.conformal_separator_balance_of_mixed_AB hconf W hWA hWB hW_ge3 Ds
    hD_conn hD_disj hD_disjW hD_adj hD0_iso
  have hsum : cardFin n (fun a => W (.inl a)) + cardFin n (fun b => W (.inr b)) = cardV n W :=
    (cardV_eq_add W).symm
  by_cases hWA2 : 2 ≤ cardFin n (fun a => W (.inl a))
  · have hA := G.conformal_separator_balance_of_two_A hconf W hWA2 hW_ge3 Ds
      hD_conn hD_disj hD_disjW hD_adj hD0_iso
    omega
  · have hWB2 : 2 ≤ cardFin n (fun b => W (.inr b)) := by omega
    have hB := G.conformal_separator_balance_of_two_B hconf W hWB2 hW_ge3 Ds
      hD_conn hD_disj hD_disjW hD_adj hD0_iso
    omega

end ParitySwap
end BipGraph
end GorskyKuske
