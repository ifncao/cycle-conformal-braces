/-
Copyright (c) 2026 Open Math Problems Contributors.
Finite simple graphs `SGraph N`, walk/path/cycle API, Göring's (2000) short constructive
proof of Menger's Theorem (`SGraph.menger_AB`), Menger fan theorem (`SGraph.menger_fan`),
two-path cycle theorem (`SGraph.menger_two_paths_of_nonadj`), and cycle fan-rerouting
(`SGraph.fan_reroute_cycle`). Uses only Lean core axioms (`[propext, Classical.choice, Quot.sound]`).
-/
import GorskyKuske.FinCard

namespace GorskyKuske

open Classical

/-! ### Generic List & Pigeonhole Helpers -/

section ListHelpers

def firstOpt {α : Type _} : List α → Option α
  | [] => none
  | x :: _ => some x

def lastOpt {α : Type _} : List α → Option α
  | [] => none
  | [x] => some x
  | _ :: y :: ys => lastOpt (y :: ys)

theorem list_split_mem {α : Type _} (x : α) (xs : List α) (hx : x ∈ xs) :
    ∃ pre post : List α, xs = pre ++ x :: post := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil hx)
  | cons y ys ih =>
    rw [List.mem_cons] at hx
    rcases hx with rfl | hys
    · exact ⟨[], ys, rfl⟩
    · rcases ih hys with ⟨pre, post, hys_eq⟩
      exact ⟨y :: pre, post, by rw [hys_eq]; rfl⟩

theorem lastOpt_cons_ne_nil {α : Type _} (x : α) (l : List α) (hl : l ≠ []) :
    lastOpt (x :: l) = lastOpt l := by
  cases l with
  | nil => exact False.elim (hl rfl)
  | cons _ _ => rfl

theorem lastOpt_append_cons {α : Type _} (pre : List α) (x : α) (post : List α) :
    lastOpt (pre ++ x :: post) = lastOpt (x :: post) := by
  induction pre with
  | nil => rfl
  | cons _ ys ih =>
    cases ys with
    | nil => rfl
    | cons _ _ => exact ih

theorem lastOpt_append_ne_nil {α : Type _} (a b : List α) (ha : a ≠ []) (hb : b ≠ []) :
    lastOpt (a ++ b) = lastOpt b := by
  induction a with
  | nil => exact False.elim (ha rfl)
  | cons _ xs ih =>
    cases xs with
    | nil => exact lastOpt_cons_ne_nil _ b hb
    | cons _ _ => exact ih (by simp)

theorem lastOpt_snoc {α : Type _} (l : List α) (z : α) : lastOpt (l ++ [z]) = some z := by
  induction l with
  | nil => rfl
  | cons _ as ih =>
    cases as with
    | nil => rfl
    | cons _ _ => exact ih

theorem firstOpt_snoc_of_ne_nil {α : Type _} (l : List α) (hl : l ≠ []) (z : α) :
    firstOpt (l ++ [z]) = firstOpt l := by
  cases l with
  | nil => exact False.elim (hl rfl)
  | cons _ _ => rfl

theorem firstOpt_append_of_ne_nil {α : Type _} (a b : List α) (ha : a ≠ []) :
    firstOpt (a ++ b) = firstOpt a := by
  cases a with
  | nil => exact False.elim (ha rfl)
  | cons _ _ => rfl

theorem tail_append_of_ne_nil {α : Type _} : ∀ (a b : List α), a ≠ [] → (a ++ b).tail = a.tail ++ b
  | [], _, h => False.elim (h rfl)
  | _ :: _, _, _ => rfl

theorem firstOpt_reverse {α : Type _} : ∀ l : List α, firstOpt l.reverse = lastOpt l
  | [] => rfl
  | [_] => rfl
  | x :: y :: ys => by
    have hne : (y :: ys).reverse ≠ [] := by simp
    rw [List.reverse_cons, firstOpt_append_of_ne_nil _ [x] hne]
    exact firstOpt_reverse (y :: ys)

theorem lastOpt_reverse {α : Type _} (l : List α) : lastOpt l.reverse = firstOpt l := by
  have h := firstOpt_reverse l.reverse
  simpa using h.symm

theorem mem_of_firstOpt_eq {α : Type _} {l : List α} {x : α} (h : firstOpt l = some x) : x ∈ l := by
  cases l with
  | nil => simp [firstOpt] at h
  | cons _ _ => cases h; exact List.mem_cons_self

theorem mem_of_lastOpt_eq {α : Type _} : ∀ {l : List α} {x : α}, lastOpt l = some x → x ∈ l
  | [], _, h => by simp [lastOpt] at h
  | [_], _, h => by simp only [lastOpt] at h; cases h; exact List.mem_cons_self
  | y :: z :: zs, _, h => List.mem_cons_of_mem y (mem_of_lastOpt_eq h)

theorem firstOpt_get0 {α : Type _} : ∀ (l : List α) (h : l ≠ []),
    firstOpt l = some (l[0]'(by cases l <;> simp_all))
  | [], h => False.elim (h rfl)
  | _ :: _, _ => rfl

theorem lastOpt_getLast {α : Type _} : ∀ (l : List α) (h : l ≠ []),
    lastOpt l = some (l[l.length - 1]'(by cases l <;> simp_all))
  | [], h => False.elim (h rfl)
  | [_], _ => rfl
  | x :: y :: ys, _ => by
    rw [lastOpt_cons_ne_nil x (y :: ys) (by simp), lastOpt_getLast (y :: ys) (by simp)]
    rfl

theorem nodup_getElem_inj' {α : Type _} :
    ∀ {l : List α}, l.Nodup → ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length), l[i] = l[j] → i = j
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, _, 0, 0, _, _, _ => rfl
  | _ :: xs, hl, 0, j + 1, _, hj, heq => by
    rw [List.nodup_cons] at hl
    exfalso
    have hj' : j < xs.length := Nat.lt_of_succ_lt_succ hj
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact hl.1 (heq ▸ List.getElem_mem hj')
  | _ :: xs, hl, i + 1, 0, hi, _, heq => by
    rw [List.nodup_cons] at hl
    exfalso
    have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact hl.1 (heq ▸ List.getElem_mem hi')
  | _ :: xs, hl, i + 1, j + 1, hi, hj, heq => by
    rw [List.nodup_cons] at hl
    have hij := nodup_getElem_inj' hl.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq
    omega

theorem nodup_reverse' {α : Type _} : ∀ {l : List α}, l.Nodup → l.reverse.Nodup
  | [], h => h
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    rw [List.reverse_cons, List.nodup_append]
    refine ⟨nodup_reverse' h.2, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
    intro a ha b hb hab
    simp only [List.mem_singleton] at hb; subst hb; subst hab
    exact h.1 (List.mem_reverse.mp ha)

theorem tail_mem_ne_first {α : Type _} {l : List α} (hn : l.Nodup) {u x : α}
    (hfst : firstOpt l = some u) (hx : x ∈ l.tail) : x ≠ u := by
  cases l with
  | nil => simp [firstOpt] at hfst
  | cons y ys =>
    simp only [firstOpt] at hfst
    cases hfst
    rw [List.nodup_cons] at hn
    intro heq; subst heq; exact hn.1 hx

theorem dropLast_mem_ne_last {α : Type _} : ∀ {l : List α}, l.Nodup → ∀ {v x : α},
    lastOpt l = some v → x ∈ l.dropLast → x ≠ v
  | [], _, _, _, h, _ => by simp [lastOpt] at h
  | [_], _, _, _, _, hx => by simp at hx
  | _ :: z :: zs, hn, v, x, hlst, hx => by
    rw [List.nodup_cons] at hn
    simp only [List.dropLast_cons_cons, List.mem_cons] at hx
    have hlst' : lastOpt (z :: zs) = some v := hlst
    rcases hx with rfl | hmem
    · intro heq; subst heq; exact hn.1 (mem_of_lastOpt_eq hlst')
    · exact dropLast_mem_ne_last hn.2 hlst' hmem

theorem mem_dropLast_subset {α : Type _} : ∀ (l : List α) {x : α}, x ∈ l.dropLast → x ∈ l
  | [], _, h => False.elim (by simp at h)
  | [_], _, h => False.elim (by simp at h)
  | x :: y :: ys, _, h => by
    simp only [List.dropLast_cons_cons] at h
    rcases List.mem_cons.mp h with rfl | h'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem x (mem_dropLast_subset (y :: ys) h')

theorem nodup_dropLast {α : Type _} : ∀ (l : List α), l.Nodup → l.dropLast.Nodup
  | [], h => h
  | [_], _ => List.nodup_nil
  | x :: y :: ys, hn => by
    rw [List.nodup_cons] at hn
    simp only [List.dropLast_cons_cons, List.nodup_cons]
    exact ⟨fun hm => hn.1 (mem_dropLast_subset (y :: ys) hm), nodup_dropLast (y :: ys) hn.2⟩

theorem dropLast_snoc_last {α : Type _} : ∀ (l : List α), l ≠ [] → ∀ v : α,
    lastOpt l = some v → l = l.dropLast ++ [v]
  | [], h, _, _ => False.elim (h rfl)
  | [_], _, _, hlst => by simp only [lastOpt] at hlst; cases hlst; rfl
  | x :: y :: ys, _, v, hlst => by
    have ih := dropLast_snoc_last (y :: ys) (by simp) v hlst
    simp only [List.dropLast_cons_cons, List.cons_append]
    exact congrArg (x :: ·) ih

theorem dropLast_reverse_eq_tail {α : Type _} : ∀ l : List α, l.dropLast.reverse = l.reverse.tail
  | [] => rfl
  | [_] => by simp
  | x :: y :: ys => by
    have ih := dropLast_reverse_eq_tail (y :: ys)
    rw [List.dropLast_cons_cons, List.reverse_cons, List.reverse_cons, ih,
      tail_append_of_ne_nil _ [x] (by simp)]

theorem lastOpt_dropLast_reverse {α : Type _} : ∀ {l : List α} {w : α},
    firstOpt l = some w → 2 ≤ l.length → lastOpt l.dropLast.reverse = some w
  | [], _, h, _ => by simp [firstOpt] at h
  | [_], _, _, hlen => by simp at hlen
  | _ :: _ :: _, _, hfst, _ => by
    simp only [firstOpt] at hfst
    cases hfst
    rw [lastOpt_reverse]
    rfl

/-- Build a duplicate-free list of elements in `l` satisfying `P`. -/
noncomputable def sFilter {α : Type _} (P : α → Prop) : List α → List α
  | [] => []
  | x :: xs => if P x then x :: sFilter P xs else sFilter P xs

theorem mem_sFilter {α : Type _} {P : α → Prop} : ∀ {l : List α} {x : α},
    x ∈ sFilter P l ↔ x ∈ l ∧ P x
  | [], _ => by simp [sFilter]
  | y :: ys, x => by
    dsimp only [sFilter]
    split
    · rename_i hp
      rw [List.mem_cons, List.mem_cons]
      constructor
      · rintro (rfl | h); exact ⟨Or.inl rfl, hp⟩; have ih := mem_sFilter.mp h; exact ⟨Or.inr ih.1, ih.2⟩
      · rintro ⟨rfl | hy, hx⟩; exact Or.inl rfl; exact Or.inr (mem_sFilter.mpr ⟨hy, hx⟩)
    · rename_i hnp
      rw [List.mem_cons]
      constructor
      · intro h; have ih := mem_sFilter.mp h; exact ⟨Or.inr ih.1, ih.2⟩
      · rintro ⟨rfl | hy, hx⟩; exact False.elim (hnp hx); exact mem_sFilter.mpr ⟨hy, hx⟩

theorem length_sFilter {α : Type _} (P : α → Prop) : ∀ l : List α,
    (sFilter P l).length = listCard l P
  | [] => rfl
  | x :: xs => by
    dsimp only [sFilter]
    rw [listCard_cons]
    split <;> simp [length_sFilter P xs] <;> omega

theorem nodup_sFilter {α : Type _} (P : α → Prop) : ∀ {l : List α}, l.Nodup → (sFilter P l).Nodup
  | [], h => h
  | _ :: xs, hn => by
    rw [List.nodup_cons] at hn
    dsimp only [sFilter]
    split
    · refine List.nodup_cons.mpr ⟨fun hm => hn.1 (mem_sFilter.mp hm).1, nodup_sFilter P hn.2⟩
    · exact nodup_sFilter P hn.2

/-- Truncate a non-empty list at its first element satisfying `P`. -/
noncomputable def takeUntilFirst {α : Type _} (P : α → Prop) : List α → List α
  | [] => []
  | x :: xs => if P x then [x] else x :: takeUntilFirst P xs

theorem takeUntilFirst_ne_nil {α : Type _} {P : α → Prop} :
    ∀ {l : List α}, l ≠ [] → takeUntilFirst P l ≠ []
  | [], h => False.elim (h rfl)
  | _ :: _, _ => by
    dsimp only [takeUntilFirst]
    split <;> simp

theorem firstOpt_takeUntilFirst {α : Type _} {P : α → Prop} :
    ∀ {l : List α}, l ≠ [] → firstOpt (takeUntilFirst P l) = firstOpt l
  | [], h => False.elim (h rfl)
  | _ :: _, _ => by
    dsimp only [takeUntilFirst]
    split <;> rfl

theorem takeUntilFirst_subset {α : Type _} {P : α → Prop} :
    ∀ {l : List α} {z : α}, z ∈ takeUntilFirst P l → z ∈ l
  | [], _, h => False.elim (List.not_mem_nil h)
  | x :: xs, z, h => by
    dsimp only [takeUntilFirst] at h
    split at h
    · simp only [List.mem_singleton] at h; subst h; exact List.mem_cons_self
    · rw [List.mem_cons] at h ⊢
      rcases h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (takeUntilFirst_subset h)

theorem takeUntilFirst_nodup {α : Type _} {P : α → Prop} :
    ∀ {l : List α}, l.Nodup → (takeUntilFirst P l).Nodup
  | [], h => h
  | _ :: _, h => by
    rw [List.nodup_cons] at h
    dsimp only [takeUntilFirst]
    split
    · exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
    · refine List.nodup_cons.mpr ⟨?_, takeUntilFirst_nodup h.2⟩
      intro hx; exact h.1 (takeUntilFirst_subset hx)

theorem takeUntilFirst_last {α : Type _} {P : α → Prop} :
    ∀ {l : List α}, (∃ x ∈ l, P x) →
      ∃ v, lastOpt (takeUntilFirst P l) = some v ∧ P v ∧
        ∀ w ∈ takeUntilFirst P l, P w → w = v
  | [], ⟨_, h, _⟩ => False.elim (List.not_mem_nil h)
  | x :: xs, ⟨z, hz, hPz⟩ => by
    dsimp only [takeUntilFirst]
    by_cases hPx : P x
    · simp only [hPx, ite_true]
      refine ⟨x, rfl, hPx, fun w hw _ => ?_⟩
      simpa using hw
    · simp only [hPx, ite_false]
      rw [List.mem_cons] at hz
      have hxs : ∃ w ∈ xs, P w := by
        rcases hz with rfl | hz
        · exact False.elim (hPx hPz)
        · exact ⟨z, hz, hPz⟩
      rcases takeUntilFirst_last hxs with ⟨v, hlst, hPv, huniq⟩
      have hne : takeUntilFirst P xs ≠ [] := takeUntilFirst_ne_nil (by
        intro h0; rw [h0] at hxs; rcases hxs with ⟨_, hm, _⟩; exact List.not_mem_nil hm)
      refine ⟨v, ?_, hPv, ?_⟩
      · rw [lastOpt_cons_ne_nil x _ hne]; exact hlst
      · intro w hw hPw
        rw [List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact False.elim (hPx hPw)
        · exact huniq w hw hPw

/-- Keep the suffix of a list starting at its last element satisfying `P`. -/
noncomputable def dropUntilLast {α : Type _} (P : α → Prop) (l : List α) : List α :=
  (takeUntilFirst P l.reverse).reverse

theorem dropUntilLast_ne_nil {α : Type _} {P : α → Prop} {l : List α} (hl : l ≠ []) :
    dropUntilLast P l ≠ [] := by
  intro h0
  have hrev := List.reverse_eq_nil_iff.mp h0
  exact takeUntilFirst_ne_nil (by intro hr; exact hl (List.reverse_eq_nil_iff.mp hr)) hrev

theorem lastOpt_dropUntilLast {α : Type _} {P : α → Prop} {l : List α} (hl : l ≠ []) :
    lastOpt (dropUntilLast P l) = lastOpt l := by
  dsimp only [dropUntilLast]
  rw [lastOpt_reverse, firstOpt_takeUntilFirst (by intro hr; exact hl (List.reverse_eq_nil_iff.mp hr)),
    firstOpt_reverse]

theorem dropUntilLast_subset {α : Type _} {P : α → Prop} {l : List α} {z : α}
    (hz : z ∈ dropUntilLast P l) : z ∈ l := by
  dsimp only [dropUntilLast] at hz
  exact List.mem_reverse.mp (takeUntilFirst_subset (List.mem_reverse.mp hz))

theorem dropUntilLast_nodup {α : Type _} {P : α → Prop} {l : List α} (hn : l.Nodup) :
    (dropUntilLast P l).Nodup :=
  nodup_reverse' (takeUntilFirst_nodup (nodup_reverse' hn))

theorem dropUntilLast_first {α : Type _} {P : α → Prop} {l : List α} (hex : ∃ x ∈ l, P x) :
    ∃ u, firstOpt (dropUntilLast P l) = some u ∧ P u ∧
      ∀ w ∈ dropUntilLast P l, P w → w = u := by
  rcases hex with ⟨x, hx, hPx⟩
  rcases takeUntilFirst_last (P := P) ⟨x, List.mem_reverse.mpr hx, hPx⟩ with
    ⟨u, hlst, hPu, huniq⟩
  refine ⟨u, ?_, hPu, ?_⟩
  · dsimp only [dropUntilLast]; rw [firstOpt_reverse]; exact hlst
  · intro w hw hPw
    exact huniq w (List.mem_reverse.mp hw) hPw

theorem surj_of_inj_card_le {N k : Nat} (f : Fin k → Fin N) (P : Fin N → Prop)
    (hf_mem : ∀ i, P (f i)) (hf_inj : ∀ i j, f i = f j → i = j)
    (hcard : cardFin N P ≤ k) : ∀ z, P z → ∃ i, f i = z := by
  intro z hPz
  exact Classical.byContradiction fun hnone => by
    let Q : Fin N → Prop := fun w => ∃ i : Fin k, f i = w
    have hk_le : k ≤ cardFin N Q := by
      have h1 := cardFin_le_of_inj f (fun _ => True) Q (fun i _ => ⟨i, rfl⟩)
        (fun i _ j _ heq => hf_inj i j heq)
      simpa [cardFin_true] using h1
    have hlt : cardFin N Q < cardFin N P :=
      cardFin_strict_mono (fun _ ⟨i, hi⟩ => hi ▸ hf_mem i) ⟨z, fun ⟨i, hi⟩ => hnone ⟨i, hi⟩, hPz⟩
    omega

theorem finSum_lt_of_mono_strict {r : Nat} {f g : Fin r → Nat}
    (hle : ∀ i, f i ≤ g i) (hlt : ∃ i₀ : Fin r, f i₀ < g i₀) :
    finSum r f < finSum r g := by
  induction r with
  | zero => rcases hlt with ⟨i₀, _⟩; exact Fin.elim0 i₀
  | succ r ih =>
    simp only [finSum_succ]
    rcases hlt with ⟨i₀, hi₀⟩
    refine Fin.cases (fun h0 => ?_) (fun j hj => ?_) i₀ hi₀
    · have hrest := finSum_mono (r := r) (fun k => hle k.succ)
      omega
    · have h0 := hle 0
      have hrest := ih (fun k => hle k.succ) ⟨j, hj⟩
      omega

end ListHelpers

/-! ### Finite Simple Graphs `SGraph N` -/

structure SGraph (N : Nat) where
  adj : Fin N → Fin N → Prop
  symm : ∀ {u v}, adj u v → adj v u
  loopless : ∀ u, ¬ adj u u

namespace SGraph

section Basics
variable {N : Nat} (G : SGraph N)

def delEdge (x y : Fin N) : SGraph N where
  adj u v := G.adj u v ∧ ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))
  symm h := ⟨G.symm h.1, fun hbad => h.2 (hbad.elim (fun h1 => Or.inr ⟨h1.2, h1.1⟩)
    (fun h2 => Or.inl ⟨h2.2, h2.1⟩))⟩
  loopless u h := G.loopless u h.1

noncomputable def edgeCount : Nat :=
  finSum N (fun u => cardFin N (fun v => G.adj u v))

theorem edgeCount_delEdge_lt {x y : Fin N} (hadj : G.adj x y) :
    (G.delEdge x y).edgeCount < G.edgeCount := by
  unfold edgeCount
  apply finSum_lt_of_mono_strict
  · intro u
    exact cardFin_mono (fun v hv => hv.1)
  · refine ⟨x, ?_⟩
    apply cardFin_strict_mono (fun v hv => hv.1)
    exact ⟨y, fun h => h.2 (Or.inl ⟨rfl, rfl⟩), hadj⟩

theorem no_adj_of_edgeCount_zero (h0 : G.edgeCount = 0) (u v : Fin N) : ¬ G.adj u v := by
  intro hadj
  have hp1 : 0 < cardFin N (fun w => G.adj u w) := cardFin_pos_iff.mpr ⟨v, hadj⟩
  have hge := finSum_ge_of_elem (fun u' => cardFin N (fun w => G.adj u' w)) u
  unfold edgeCount at h0
  omega

/-- Reachability inside `U : Fin N → Prop`. -/
inductive ReachIn (U : Fin N → Prop) : Fin N → Fin N → Prop
  | refl {x} (hx : U x) : ReachIn U x x
  | step {x y z} : ReachIn U x y → U z → G.adj y z → ReachIn U x z

theorem reachIn_fst_mem {U : Fin N → Prop} {x y : Fin N} (h : G.ReachIn U x y) : U x := by
  induction h with
  | refl hx => exact hx
  | step _ _ _ ih => exact ih

theorem reachIn_snd_mem {U : Fin N → Prop} {x y : Fin N} (h : G.ReachIn U x y) : U y := by
  induction h with
  | refl hx => exact hx
  | step _ hz _ _ => exact hz

theorem reachIn_trans {U : Fin N → Prop} {x y z : Fin N}
    (h1 : G.ReachIn U x y) (h2 : G.ReachIn U y z) : G.ReachIn U x z := by
  induction h2 with
  | refl _ => exact h1
  | step _ hz hadj ih => exact ReachIn.step ih hz hadj

theorem reachIn_symm {U : Fin N → Prop} {x y : Fin N} (h : G.ReachIn U x y) : G.ReachIn U y x := by
  induction h with
  | refl hx => exact ReachIn.refl hx
  | step hxy hz hadj ih =>
    have hs : G.ReachIn U _ _ := ReachIn.step (ReachIn.refl hz) (G.reachIn_snd_mem hxy) (G.symm hadj)
    exact G.reachIn_trans hs ih

theorem reachIn_mono {U W : Fin N → Prop} (hsub : ∀ x, U x → W x) {x y : Fin N}
    (h : G.ReachIn U x y) : G.ReachIn W x y := by
  induction h with
  | refl hx => exact ReachIn.refl (hsub _ hx)
  | step _ hz hadj ih => exact ReachIn.step ih (hsub _ hz) hadj

def AdjChain : List (Fin N) → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => G.adj x y ∧ AdjChain (y :: rest)

@[simp] theorem adjChain_nil : G.AdjChain [] := trivial
@[simp] theorem adjChain_singleton (x : Fin N) : G.AdjChain [x] := trivial
@[simp] theorem adjChain_cons_cons (x y : Fin N) (rest : List (Fin N)) :
    G.AdjChain (x :: y :: rest) ↔ G.adj x y ∧ G.AdjChain (y :: rest) := Iff.rfl

theorem adjChain_mono {G₁ G₂ : SGraph N} (hsub : ∀ u v, G₁.adj u v → G₂.adj u v) :
    ∀ {p : List (Fin N)}, G₁.AdjChain p → G₂.AdjChain p
  | [], h => h
  | [_], h => h
  | x :: y :: _rest, ⟨hxy, hrest⟩ => ⟨hsub x y hxy, adjChain_mono hsub hrest⟩

theorem adjChain_snoc : ∀ (l : List (Fin N)) (y z : Fin N),
    lastOpt l = some y → G.AdjChain l → G.adj y z → G.AdjChain (l ++ [z])
  | [], _, _, hl, _, _ => by simp [lastOpt] at hl
  | [_], _, _, hl, _, hadj => by
    simp only [lastOpt] at hl; cases hl; exact ⟨hadj, trivial⟩
  | _ :: b :: bs, y, z, hl, hc, hadj =>
    ⟨hc.1, adjChain_snoc (b :: bs) y z hl hc.2 hadj⟩

theorem adjChain_tail : ∀ {l : List (Fin N)}, G.AdjChain l → G.AdjChain l.tail
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, hc => hc.2

theorem adjChain_append_right : ∀ (pre : List (Fin N)) (x : Fin N) (post : List (Fin N)),
    G.AdjChain (pre ++ x :: post) → G.AdjChain (x :: post)
  | [], _, _, h => h
  | [_], _, _, h => h.2
  | _ :: y :: ys, x, post, h => adjChain_append_right (y :: ys) x post h.2

theorem adjChain_append_left : ∀ (a b : List (Fin N)), G.AdjChain (a ++ b) → G.AdjChain a
  | [], _ => fun _ => trivial
  | [_], _ => fun _ => trivial
  | _ :: y :: ys, b => fun ⟨h1, h2⟩ => ⟨h1, adjChain_append_left (y :: ys) b h2⟩

theorem adjChain_append_link : ∀ (a b : List (Fin N)),
    a ≠ [] → b ≠ [] → G.AdjChain a → G.AdjChain b →
    (∀ u v, lastOpt a = some u → firstOpt b = some v → G.adj u v) →
    G.AdjChain (a ++ b)
  | [], _, ha, _, _, _, _ => False.elim (ha rfl)
  | [_], [], _, hb, _, _, _ => False.elim (hb rfl)
  | [x], y :: _, _, _, _, hcb, hl => ⟨hl x y rfl rfl, hcb⟩
  | _ :: a :: as, b, _, hb, hca, hcb, hl =>
    ⟨hca.1, adjChain_append_link (a :: as) b (by simp) hb hca.2 hcb hl⟩

theorem adjChain_reverse : ∀ (l : List (Fin N)), G.AdjChain l → G.AdjChain l.reverse
  | [] => fun _ => trivial
  | [_] => fun _ => trivial
  | x :: y :: ys => fun ⟨hxy, hrest⟩ => by
    have ih := adjChain_reverse (y :: ys) hrest
    rw [List.reverse_cons]
    refine adjChain_snoc G (y :: ys).reverse y x ?_ ih (G.symm hxy)
    rw [lastOpt_reverse]; rfl

theorem adjChain_dropLast : ∀ (l : List (Fin N)), G.AdjChain l → G.AdjChain l.dropLast
  | [] => fun _ => trivial
  | [_] => fun _ => trivial
  | [_, _] => fun _ => trivial
  | _ :: y :: z :: zs => fun ⟨hxy, hrest⟩ =>
    ⟨hxy, adjChain_dropLast (y :: z :: zs) hrest⟩

theorem adjChain_take : ∀ (k : Nat) (l : List (Fin N)), G.AdjChain l → G.AdjChain (l.take k)
  | 0, _, _ => by simp
  | _ + 1, [], _ => by simp
  | _ + 1, [_], _ => by simp
  | 1, _ :: _ :: _, _ => by simp
  | k + 2, x :: y :: ys, ⟨hxy, hrest⟩ => by
    have h1 : (x :: y :: ys).take (k + 2) = x :: y :: ys.take k := rfl
    have h2 : (y :: ys).take (k + 1) = y :: ys.take k := rfl
    have ih := adjChain_take (k + 1) (y :: ys) hrest
    rw [h1]; rw [h2] at ih
    exact ⟨hxy, ih⟩

theorem adjChain_drop : ∀ (k : Nat) (l : List (Fin N)), G.AdjChain l → G.AdjChain (l.drop k)
  | 0, _, h => h
  | _ + 1, [], _ => trivial
  | _ + 1, [_], _ => by simp
  | k + 1, _ :: y :: ys, ⟨_, hrest⟩ => adjChain_drop k (y :: ys) hrest

theorem adjChain_takeUntilFirst (P : Fin N → Prop) :
    ∀ {l : List (Fin N)}, G.AdjChain l → G.AdjChain (takeUntilFirst P l)
  | [], h => h
  | x :: xs, h => by
    dsimp only [takeUntilFirst]
    split
    · trivial
    · cases xs with
      | nil => simp [takeUntilFirst]
      | cons y ys =>
        have hch := adjChain_takeUntilFirst P h.2
        have hfst : firstOpt (takeUntilFirst P (y :: ys)) = some y := firstOpt_takeUntilFirst (by simp)
        cases htk : takeUntilFirst P (y :: ys) with
        | nil => exact False.elim (takeUntilFirst_ne_nil (by simp) htk)
        | cons u _ =>
          rw [htk] at hfst hch
          have hu : u = y := Option.some.inj hfst
          subst hu
          exact ⟨h.1, hch⟩

theorem adjChain_dropUntilLast (P : Fin N → Prop) {l : List (Fin N)} (hc : G.AdjChain l) :
    G.AdjChain (dropUntilLast P l) :=
  G.adjChain_reverse _ (G.adjChain_takeUntilFirst P (G.adjChain_reverse l hc))

theorem adjChain_getElem : ∀ (l : List (Fin N)), G.AdjChain l →
    ∀ (i : Nat) (hi : i + 1 < l.length), G.adj (l[i]'(by omega)) (l[i + 1]'hi)
  | [], _, _, hi => absurd hi (by simp)
  | [_], _, _, hi => absurd hi (by simp)
  | _ :: _ :: _, hchain, 0, _ => hchain.1
  | _ :: y :: rest, hchain, i + 1, hi =>
    adjChain_getElem (y :: rest) hchain.2 i (Nat.lt_of_succ_lt_succ hi)

theorem reachIn_of_adjChain : ∀ (p : List (Fin N)) (U : Fin N → Prop),
    G.AdjChain p → (∀ z ∈ p, U z) → ∀ {u v}, firstOpt p = some u → lastOpt p = some v →
    G.ReachIn U u v
  | [], _, _, _, _, _, hf, _ => by simp [firstOpt] at hf
  | [x], U, _, hU, u, v, hf, hl => by
    simp only [firstOpt] at hf; simp only [lastOpt] at hl
    have hxu : x = u := Option.some.inj hf
    have hxv : x = v := Option.some.inj hl
    rw [← hxu, ← hxv]
    exact ReachIn.refl (hU x List.mem_cons_self)
  | x :: y :: ys, U, ⟨hxy, hrest⟩, hU, u, v, hf, hl => by
    simp only [firstOpt] at hf
    have hxu : x = u := Option.some.inj hf
    subst hxu
    have h1 : G.ReachIn U x y :=
      ReachIn.step (ReachIn.refl (hU x List.mem_cons_self))
        (hU y (List.mem_cons_of_mem x List.mem_cons_self)) hxy
    have h2 : G.ReachIn U y v :=
      reachIn_of_adjChain (y :: ys) U hrest (fun z hz => hU z (List.mem_cons_of_mem x hz)) rfl hl
    exact G.reachIn_trans h1 h2

theorem reachIn_exists_walk {U : Fin N → Prop} {u v : Fin N} (h : G.ReachIn U u v) :
    ∃ w : List (Fin N), w ≠ [] ∧ firstOpt w = some u ∧ lastOpt w = some v ∧
      (∀ z ∈ w, U z) ∧ G.AdjChain w := by
  induction h with
  | refl hx =>
    exact ⟨[_], by simp, rfl, rfl, fun z hz => by simp at hz; subst hz; exact hx, trivial⟩
  | step _ hz hadj ih =>
    rcases ih with ⟨w, hwne, hfst, hlst, hmem, hchain⟩
    refine ⟨w ++ [_], by cases w <;> simp, ?_, lastOpt_snoc w _, ?_, G.adjChain_snoc w _ _ hlst hchain hadj⟩
    · rw [firstOpt_snoc_of_ne_nil w hwne _]; exact hfst
    · intro a ha
      rw [List.mem_append] at ha
      rcases ha with ha | ha
      · exact hmem a ha
      · simp at ha; subst ha; exact hz

theorem walk_to_simple_path_len (U : Fin N → Prop) :
    ∀ k : Nat, ∀ w : List (Fin N), w.length = k → w ≠ [] → (∀ z ∈ w, U z) → G.AdjChain w →
      ∃ p : List (Fin N), p.Nodup ∧ (∀ z ∈ p, z ∈ w) ∧ firstOpt p = firstOpt w ∧
        lastOpt p = lastOpt w ∧ G.AdjChain p := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro w hlen hne hmem hchain
    cases w with
    | nil => exact False.elim (hne rfl)
    | cons x xs =>
      by_cases hx_in : x ∈ xs
      · rcases list_split_mem x xs hx_in with ⟨pre, post, hxs⟩
        let w' := x :: post
        have hw'_len : w'.length < k := by
          rw [← hlen, hxs]; simp [w', List.length_append, List.length_cons]; omega
        have hw'_mem : ∀ z ∈ w', U z := by
          intro z hz; apply hmem
          simp only [w', List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact List.mem_cons_self
          · rw [hxs]; exact List.mem_cons_of_mem x (List.mem_append_right pre (List.mem_cons_of_mem x hz))
        have hw'_chain : G.AdjChain w' := by
          have heq : x :: xs = (x :: pre) ++ x :: post := by rw [hxs]; rfl
          rw [heq] at hchain
          exact G.adjChain_append_right (x :: pre) x post hchain
        rcases ih w'.length hw'_len w' rfl (by simp [w']) hw'_mem hw'_chain with
          ⟨p, hp_nodup, hp_sub, hp_fst, hp_lst, hp_chain⟩
        refine ⟨p, hp_nodup, ?_, hp_fst, ?_, hp_chain⟩
        · intro z hz
          have hz' := hp_sub z hz
          rw [List.mem_cons] at hz' ⊢
          rcases hz' with rfl | hpost
          · exact Or.inl rfl
          · right; rw [hxs]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hpost)
        · rw [hp_lst]
          have heq : x :: xs = (x :: pre) ++ x :: post := by rw [hxs]; rfl
          rw [heq, lastOpt_append_cons]
      · cases xs with
        | nil =>
          exact ⟨[x], List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, fun _ hz => hz, rfl, rfl, trivial⟩
        | cons y ys =>
          have hxs_len : (y :: ys).length < k := by rw [← hlen]; simp
          have hxs_mem : ∀ z ∈ y :: ys, U z := fun z hz => hmem z (List.mem_cons_of_mem x hz)
          rcases ih (y :: ys).length hxs_len (y :: ys) rfl (by simp) hxs_mem hchain.2 with
            ⟨p, hp_nodup, hp_sub, hp_fst, hp_lst, hp_chain⟩
          have hpx_not : x ∉ p := fun hxp => hx_in (hp_sub x hxp)
          have hp_ne : p ≠ [] := by intro h0; simp [h0, firstOpt] at hp_fst
          refine ⟨x :: p, List.nodup_cons.mpr ⟨hpx_not, hp_nodup⟩, ?_, rfl, ?_, ?_⟩
          · intro z hz
            rw [List.mem_cons] at hz ⊢
            rcases hz with rfl | hzp
            · exact Or.inl rfl
            · exact Or.inr (hp_sub z hzp)
          · rw [lastOpt_cons_ne_nil x p hp_ne, hp_lst]; rfl
          · cases p with
            | nil => exact False.elim (hp_ne rfl)
            | cons p0 _ =>
              simp only [firstOpt] at hp_fst
              cases hp_fst
              exact ⟨hchain.1, hp_chain⟩

def IsSimplePath (p : List (Fin N)) (u v : Fin N) : Prop :=
  p ≠ [] ∧ p.Nodup ∧ firstOpt p = some u ∧ lastOpt p = some v ∧ G.AdjChain p

theorem IsSimplePath.reverse {p : List (Fin N)} {u v : Fin N} (hp : G.IsSimplePath p u v) :
    G.IsSimplePath p.reverse v u :=
  ⟨by intro h; apply hp.1; exact List.reverse_eq_nil_iff.mp h,
   nodup_reverse' hp.2.1,
   (firstOpt_reverse p).trans hp.2.2.2.1,
   (lastOpt_reverse p).trans hp.2.2.1,
   G.adjChain_reverse p hp.2.2.2.2⟩

theorem exists_simple_path_of_reachIn {U : Fin N → Prop} {u v : Fin N} (h : G.ReachIn U u v) :
    ∃ p : List (Fin N), G.IsSimplePath p u v ∧ ∀ z ∈ p, U z := by
  rcases G.reachIn_exists_walk h with ⟨w, hwne, hfst, hlst, hmem, hchain⟩
  rcases G.walk_to_simple_path_len U w.length w rfl hwne hmem hchain with
    ⟨p, hpnodup, hpsub, hpfst, hplst, hpchain⟩
  have hpne : p ≠ [] := by
    intro h0; have hbad : some u = none := by rw [← hfst, ← hpfst, h0]; rfl
    cases hbad
  exact ⟨p, ⟨hpne, hpnodup, hpfst.trans hfst, hplst.trans hlst, hpchain⟩, fun z hz => hmem z (hpsub z hz)⟩

structure SimpleCycle where
  verts : List (Fin N)
  len_ge : 3 ≤ verts.length
  nodup : verts.Nodup
  edges : ∀ i : Fin verts.length,
    G.adj (verts[i.1]'i.2) (verts[(i.1 + 1) % verts.length]'(Nat.mod_lt _ (by omega)))

def simpleCycleOfChain (l : List (Fin N)) (hlen : 3 ≤ l.length)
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

theorem SimpleCycle.adjChain (C : G.SimpleCycle) : G.AdjChain C.verts := by
  suffices h : ∀ (k : Nat), k ≤ C.verts.length →
      G.AdjChain (C.verts.drop (C.verts.length - k)) by
    simpa using h C.verts.length (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro _
    rw [Nat.sub_zero, List.drop_length]
    trivial
  | succ k ih =>
    intro hsk
    let idx := C.verts.length - (k + 1)
    have hidx_lt : idx < C.verts.length := by have := C.len_ge; omega
    have hdrop : C.verts.drop idx = C.verts[idx]'hidx_lt :: C.verts.drop (idx + 1) :=
      List.drop_eq_getElem_cons hidx_lt
    have hnext_idx : C.verts.length - k = idx + 1 := by omega
    rw [hdrop]
    by_cases hk0 : k = 0
    · subst hk0
      have hnil : C.verts.drop (idx + 1) = [] := List.drop_eq_nil_of_le (by omega)
      rw [hnil]; trivial
    · have hk_lt : idx + 1 < C.verts.length := by omega
      have hdrop2 : C.verts.drop (idx + 1) = C.verts[idx + 1]'hk_lt :: C.verts.drop (idx + 2) :=
        List.drop_eq_getElem_cons hk_lt
      have ihk : G.AdjChain (C.verts.drop (idx + 1)) := by simpa [hnext_idx] using ih (by omega)
      rw [hdrop2] at ihk ⊢
      have he := C.edges ⟨idx, hidx_lt⟩
      have hmod : (idx + 1) % C.verts.length = idx + 1 := Nat.mod_eq_of_lt hk_lt
      have hadj : G.adj (C.verts[idx]'hidx_lt) (C.verts[idx + 1]'hk_lt) := by
        simpa [hmod] using he
      exact ⟨hadj, ihk⟩

theorem adjChain_delEdge_or_split (x₀ y₀ : Fin N) :
    ∀ p : List (Fin N), G.AdjChain p →
      (G.delEdge x₀ y₀).AdjChain p ∨
      ∃ pre post : List (Fin N),
        (p = pre ++ x₀ :: y₀ :: post ∨ p = pre ++ y₀ :: x₀ :: post)
  | [], _ => Or.inl trivial
  | [_], _ => Or.inl trivial
  | u :: v :: rest, ⟨huv, hrest⟩ => by
    by_cases he : (u = x₀ ∧ v = y₀) ∨ (u = y₀ ∧ v = x₀)
    · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨[], rest, Or.inl rfl⟩
      · exact Or.inr ⟨[], rest, Or.inr rfl⟩
    · rcases adjChain_delEdge_or_split x₀ y₀ (v :: rest) hrest with hdel | ⟨pre, post, hsp⟩
      · exact Or.inl ⟨⟨huv, he⟩, hdel⟩
      · rcases hsp with hsp | hsp
        · exact Or.inr ⟨u :: pre, post, Or.inl (by rw [hsp]; rfl)⟩
        · exact Or.inr ⟨u :: pre, post, Or.inr (by rw [hsp]; rfl)⟩

theorem adjChain_delEdge_of_avoid_edge (x₀ y₀ : Fin N) :
    ∀ p : List (Fin N), G.AdjChain p →
      (∀ pre post : List (Fin N), p ≠ pre ++ x₀ :: y₀ :: post ∧ p ≠ pre ++ y₀ :: x₀ :: post) →
      (G.delEdge x₀ y₀).AdjChain p := by
  intro p hp hno
  rcases G.adjChain_delEdge_or_split x₀ y₀ p hp with hok | ⟨pre, post, hsp | hsp⟩
  · exact hok
  · exact False.elim ((hno pre post).1 hsp)
  · exact False.elim ((hno pre post).2 hsp)

end Basics

/-! ### Göring (2000) Short Proof of Menger's Theorem -/

section GoringMenger
variable {N : Nat}

def IsABSeparator (G : SGraph N) (A B X : Fin N → Prop) : Prop :=
  ∀ a b, A a → B b → ¬ X a → ¬ X b → ¬ G.ReachIn (fun v => ¬ X v) a b

theorem isABSeparator_symm (G : SGraph N) {A B X : Fin N → Prop}
    (h : G.IsABSeparator A B X) : G.IsABSeparator B A X :=
  fun b a hb ha hnb hna hr => h a b ha hb hna hnb (G.reachIn_symm hr)

def DisjointABPaths (G : SGraph N) (A B : Fin N → Prop) (k : Nat) : Prop :=
  ∃ Ps : Fin k → List (Fin N),
    (∀ i, ∃ a b, A a ∧ B b ∧ G.IsSimplePath (Ps i) a b) ∧
    (∀ i j, i ≠ j → ∀ v, v ∈ Ps i → v ∉ Ps j)

private theorem delEdge_swap (G : SGraph N) (x y : Fin N) :
    G.delEdge y x = G.delEdge x y := by
  cases G
  simp only [delEdge]
  congr 1
  funext u v
  apply propext
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 (h.elim Or.inr Or.inl)⟩,
         fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 (h.elim Or.inr Or.inl)⟩⟩

private theorem goring_sep_inherit (G : SGraph N) {A B X : Fin N → Prop} {k : Nat}
    (hsep : ∀ Z, G.IsABSeparator A B Z → k ≤ cardFin N Z)
    {x₀ y₀ : Fin N} (hadj : G.adj x₀ y₀)
    (hXsep : (G.delEdge x₀ y₀).IsABSeparator A B X)
    (hno_A_y0 : ¬ ∃ a', A a' ∧ ¬ X a' ∧ (G.delEdge x₀ y₀).ReachIn (fun v => ¬ X v) a' y₀) :
    ∀ Y, (G.delEdge x₀ y₀).IsABSeparator A (fun v => X v ∨ v = x₀) Y → k ≤ cardFin N Y := by
  let G' := G.delEdge x₀ y₀
  let Xx : Fin N → Prop := fun v => X v ∨ v = x₀
  have hx₀y₀_ne : x₀ ≠ y₀ := fun heq => G.loopless x₀ (heq ▸ hadj)
  have hXx_Gsep : G.IsABSeparator A B Xx := by
    intro a b ha hb hna hnb hr
    have hr' : G'.ReachIn (fun v => ¬ X v) a b := by
      clear ha hb hna hnb
      induction hr with
      | refl hx => exact ReachIn.refl (fun hX => hx (Or.inl hX))
      | step hr' hz hadj' ih =>
        have hnu : ¬ Xx _ := G.reachIn_snd_mem hr'
        refine ReachIn.step ih (fun hX => hz (Or.inl hX)) ⟨hadj', ?_⟩
        rintro (⟨rfl, _⟩ | ⟨_, rfl⟩)
        · exact hnu (Or.inr rfl)
        · exact hz (Or.inr rfl)
    exact hXsep a b ha hb (fun h => hna (Or.inl h)) (fun h => hnb (Or.inl h)) hr'
  intro Y hY
  apply hsep Y
  intro a b ha hb _ _ hr
  rcases G.exists_simple_path_of_reachIn hr with ⟨p, hp, hpY⟩
  have hex_Xx : ∃ z ∈ p, Xx z := by
    exact Classical.byContradiction fun hnone => by
      have hmem : ∀ z ∈ p, ¬ Xx z := fun z hz hXx => hnone ⟨z, hz, hXx⟩
      have hrXx := G.reachIn_of_adjChain p (fun z => ¬ Xx z) hp.2.2.2.2 hmem hp.2.2.1 hp.2.2.2.1
      exact hXx_Gsep a b ha hb (hmem a (mem_of_firstOpt_eq hp.2.2.1))
        (hmem b (mem_of_lastOpt_eq hp.2.2.2.1)) hrXx
  let q := takeUntilFirst Xx p
  have hq_nd : q.Nodup := takeUntilFirst_nodup hp.2.1
  have hq_ch : G.AdjChain q := G.adjChain_takeUntilFirst Xx hp.2.2.2.2
  have hq_fst : firstOpt q = some a := (firstOpt_takeUntilFirst hp.1).trans hp.2.2.1
  rcases takeUntilFirst_last hex_Xx with ⟨u, hq_lst, huXx, hu_uniq⟩
  have hqY : ∀ z ∈ q, ¬ Y z := fun z hz => hpY z (takeUntilFirst_subset hz)
  have hq'_ch : G'.AdjChain q := by
    apply G.adjChain_delEdge_of_avoid_edge x₀ y₀ q hq_ch
    intro p₁ p₂
    constructor
    · intro heq
      have hx_in : x₀ ∈ q := by rw [heq]; exact List.mem_append_right _ List.mem_cons_self
      have hxu : x₀ = u := hu_uniq x₀ hx_in (Or.inr rfl)
      subst hxu
      have hlast_eq : lastOpt (p₁ ++ x₀ :: y₀ :: p₂) = some x₀ := heq ▸ hq_lst
      rw [lastOpt_append_cons] at hlast_eq
      have hx_in_tail : x₀ ∈ y₀ :: p₂ := mem_of_lastOpt_eq hlast_eq
      rw [heq] at hq_nd
      exact (List.nodup_cons.mp (List.nodup_append.mp hq_nd).2.1).1 hx_in_tail
    · intro heq
      have hx_in : x₀ ∈ q := by rw [heq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hxu : x₀ = u := hu_uniq x₀ hx_in (Or.inr rfl)
      subst hxu
      have hlast_eq : lastOpt (p₁ ++ y₀ :: x₀ :: p₂) = some x₀ := heq ▸ hq_lst
      rw [lastOpt_append_cons] at hlast_eq
      have hp2_nil : p₂ = [] := by
        cases p₂ with
        | nil => rfl
        | cons z zs =>
          have hl' : lastOpt (z :: zs) = some x₀ := hlast_eq
          have hmem2 := mem_of_lastOpt_eq hl'
          rw [heq] at hq_nd
          have hnd2 := (List.nodup_append.mp hq_nd).2.1
          have hnd3 := (List.nodup_cons.mp (List.nodup_cons.mp hnd2).2).1
          exact False.elim (hnd3 hmem2)
      subst hp2_nil
      have hx_notin : x₀ ∉ p₁ ++ [y₀] := by
        rw [heq] at hq_nd
        have hnd_app := List.nodup_append.mp hq_nd
        intro hm; rw [List.mem_append] at hm
        rcases hm with hm | hm
        · exact hnd_app.2.2 x₀ hm x₀ (List.mem_cons_of_mem y₀ List.mem_cons_self) rfl
        · simp at hm; exact hx₀y₀_ne hm
      have hpy_avoid : ∀ z ∈ p₁ ++ [y₀], ¬ X z := by
        intro z hz hXz
        have hz_q : z ∈ q := by
          rw [heq]; rw [List.mem_append] at hz
          rcases hz with hz | hz
          · exact List.mem_append_left _ hz
          · simp at hz; subst hz; exact List.mem_append_right _ List.mem_cons_self
        have hzx : z = x₀ := hu_uniq z hz_q (Or.inl hXz)
        exact hx_notin (hzx ▸ hz)
      have hpy_ch_G : G.AdjChain (p₁ ++ [y₀]) := by
        have hq1 : G.AdjChain (p₁ ++ [y₀] ++ [x₀]) := by simpa [heq, List.append_assoc] using hq_ch
        exact G.adjChain_append_left (p₁ ++ [y₀]) [x₀] hq1
      have hpy_ch_G' : G'.AdjChain (p₁ ++ [y₀]) := by
        apply G.adjChain_delEdge_of_avoid_edge x₀ y₀ _ hpy_ch_G
        intro r₁ r₂
        constructor
        · intro hbad; apply hx_notin; rw [hbad]; exact List.mem_append_right _ List.mem_cons_self
        · intro hbad; apply hx_notin; rw [hbad]; exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hpy_fst : firstOpt (p₁ ++ [y₀]) = some a := by
        rw [heq] at hq_fst
        cases p₁ with
        | nil => simpa [firstOpt] using hq_fst
        | cons _ _ => simpa [firstOpt] using hq_fst
      have ha_nX : ¬ X a := hpy_avoid a (mem_of_firstOpt_eq hpy_fst)
      exact hno_A_y0 ⟨a, ha, ha_nX, G'.reachIn_of_adjChain (p₁ ++ [y₀]) (fun v => ¬ X v)
        hpy_ch_G' hpy_avoid hpy_fst (lastOpt_snoc p₁ y₀)⟩
  have hr_G' : G'.ReachIn (fun v => ¬ Y v) a u :=
    G'.reachIn_of_adjChain q (fun v => ¬ Y v) hq'_ch hqY hq_fst hq_lst
  exact hY a u ha huXx (hqY a (mem_of_firstOpt_eq hq_fst)) (hqY u (mem_of_lastOpt_eq hq_lst)) hr_G'

private theorem goring_step_aux (G : SGraph N) {A B X : Fin N → Prop} {k : Nat}
    (hsep : ∀ Z, G.IsABSeparator A B Z → k ≤ cardFin N Z)
    {x₀ y₀ : Fin N} (hadj : G.adj x₀ y₀)
    (ih : ∀ (A' B' : Fin N → Prop),
      (∀ Z, (G.delEdge x₀ y₀).IsABSeparator A' B' Z → k ≤ cardFin N Z) →
      (G.delEdge x₀ y₀).DisjointABPaths A' B' k)
    (hXsep : (G.delEdge x₀ y₀).IsABSeparator A B X)
    (hnXx : ¬ X x₀) (hnXy : ¬ X y₀) (hXcard : cardFin N X = k - 1) (_hk1 : 1 ≤ k)
    {a₀ b₀ : Fin N} (ha₀ : A a₀) (hb₀ : B b₀) (hna₀ : ¬ X a₀) (hnb₀ : ¬ X b₀)
    {pre₀ post₀ : List (Fin N)}
    (hp₀ : G.IsSimplePath (pre₀ ++ x₀ :: y₀ :: post₀) a₀ b₀)
    (hp₀X : ∀ z ∈ pre₀ ++ x₀ :: y₀ :: post₀, ¬ X z) :
    G.DisjointABPaths A B k := by
  let G' := G.delEdge x₀ y₀
  have hr_a_x0 : G'.ReachIn (fun v => ¬ X v) a₀ x₀ := by
    have hnodup := hp₀.2.1
    have hc_pre : G.AdjChain (pre₀ ++ [x₀]) :=
      G.adjChain_append_left (pre₀ ++ [x₀]) (y₀ :: post₀) (by simpa [List.append_assoc] using hp₀.2.2.2.2)
    have hy_notin : y₀ ∉ pre₀ ++ [x₀] := by
      have hnd : (pre₀ ++ [x₀] ++ y₀ :: post₀).Nodup := by simpa [List.append_assoc] using hnodup
      rw [List.nodup_append] at hnd
      intro hm
      exact hnd.2.2 y₀ hm y₀ List.mem_cons_self rfl
    have hc' : G'.AdjChain (pre₀ ++ [x₀]) := by
      apply G.adjChain_delEdge_of_avoid_edge x₀ y₀ _ hc_pre
      intro p₁ p₂
      constructor
      · intro heq; apply hy_notin; rw [heq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · intro heq; apply hy_notin; rw [heq]; exact List.mem_append_right _ List.mem_cons_self
    have hmem : ∀ z ∈ pre₀ ++ [x₀], ¬ X z := fun z hz => by
      apply hp₀X z
      rw [List.mem_append] at hz
      rcases hz with hz | hz
      · exact List.mem_append_left _ hz
      · simp at hz; subst hz; exact List.mem_append_right _ List.mem_cons_self
    have hfst : firstOpt (pre₀ ++ [x₀]) = some a₀ := by
      have := hp₀.2.2.1
      cases pre₀ with
      | nil => simpa [firstOpt] using this
      | cons _ _ => simpa [firstOpt] using this
    exact G'.reachIn_of_adjChain (pre₀ ++ [x₀]) (fun v => ¬ X v) hc' hmem hfst (lastOpt_snoc pre₀ x₀)
  have hr_y0_b : G'.ReachIn (fun v => ¬ X v) y₀ b₀ := by
    have hnodup := hp₀.2.1
    have hc_post : G.AdjChain (y₀ :: post₀) :=
      (G.adjChain_append_right pre₀ x₀ (y₀ :: post₀) hp₀.2.2.2.2).2
    have hx_notin : x₀ ∉ y₀ :: post₀ := by
      have hnd : (pre₀ ++ x₀ :: (y₀ :: post₀)).Nodup := hnodup
      rw [List.nodup_append] at hnd
      exact (List.nodup_cons.mp hnd.2.1).1
    have hc' : G'.AdjChain (y₀ :: post₀) := by
      apply G.adjChain_delEdge_of_avoid_edge x₀ y₀ _ hc_post
      intro p₁ p₂
      constructor
      · intro heq; apply hx_notin; rw [heq]; exact List.mem_append_right _ List.mem_cons_self
      · intro heq; apply hx_notin; rw [heq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hmem : ∀ z ∈ y₀ :: post₀, ¬ X z := fun z hz =>
      hp₀X z (List.mem_append_right _ (List.mem_cons_of_mem _ hz))
    have hlst : lastOpt (y₀ :: post₀) = some b₀ := by
      have := hp₀.2.2.2.1; rw [lastOpt_append_cons] at this; exact this
    exact G'.reachIn_of_adjChain (y₀ :: post₀) (fun v => ¬ X v) hc' hmem rfl hlst
  have hno_A_y0 : ¬ ∃ a', A a' ∧ ¬ X a' ∧ G'.ReachIn (fun v => ¬ X v) a' y₀ := by
    rintro ⟨a', ha', hna', hra'⟩
    exact hXsep a' b₀ ha' hb₀ hna' hnb₀ (G'.reachIn_trans hra' hr_y0_b)
  have hno_x0_B : ¬ ∃ b', B b' ∧ ¬ X b' ∧ G'.ReachIn (fun v => ¬ X v) x₀ b' := by
    rintro ⟨b', hb', hnb', hrb'⟩
    exact hXsep a₀ b' ha₀ hb' hna₀ hnb' (G'.reachIn_trans hr_a_x0 hrb')
  let Xx : Fin N → Prop := fun v => X v ∨ v = x₀
  let Xy : Fin N → Prop := fun v => X v ∨ v = y₀
  have hXx_card : cardFin N Xx = k := by
    have hu := cardFin_union_disjoint (P := X) (Q := fun v => v = x₀) (fun v ⟨h1, h2⟩ => hnXx (h2 ▸ h1))
    rw [cardFin_singleton] at hu
    change cardFin N Xx = cardFin N X + 1 at hu
    omega
  have hXy_card : cardFin N Xy = k := by
    have hu := cardFin_union_disjoint (P := X) (Q := fun v => v = y₀) (fun v ⟨h1, h2⟩ => hnXy (h2 ▸ h1))
    rw [cardFin_singleton] at hu
    change cardFin N Xy = cardFin N X + 1 at hu
    omega
  have hsep_left : ∀ Y, G'.IsABSeparator A Xx Y → k ≤ cardFin N Y :=
    goring_sep_inherit G hsep hadj hXsep hno_A_y0
  have hsep_right : ∀ Z, G'.IsABSeparator Xy B Z → k ≤ cardFin N Z := by
    intro Z hZ
    have hsep_BA : ∀ W, G.IsABSeparator B A W → k ≤ cardFin N W :=
      fun W hW => hsep W (isABSeparator_symm G hW)
    have hXsep_BA : (G.delEdge y₀ x₀).IsABSeparator B A X := by
      rw [delEdge_swap]; exact isABSeparator_symm G' hXsep
    have hno_B_x0 : ¬ ∃ b', B b' ∧ ¬ X b' ∧ (G.delEdge y₀ x₀).ReachIn (fun v => ¬ X v) b' x₀ := by
      rw [delEdge_swap]
      rintro ⟨b', hb', hnb', hr'⟩
      exact hno_x0_B ⟨b', hb', hnb', (G.delEdge x₀ y₀).reachIn_symm hr'⟩
    have hZ_BA : (G.delEdge y₀ x₀).IsABSeparator B (fun v => X v ∨ v = y₀) Z := by
      rw [delEdge_swap]; exact isABSeparator_symm G' hZ
    exact goring_sep_inherit G hsep_BA (G.symm hadj) hXsep_BA hno_B_x0 Z hZ_BA
  rcases ih A Xx hsep_left with ⟨Ps₀, hPs₀_paths, hPs₀_disj⟩
  rcases ih Xy B hsep_right with ⟨Qs₀, hQs₀_paths, hQs₀_disj⟩
  have hPs_spec : ∀ i : Fin k, ∃ a b, A a ∧ Xx b ∧
      G'.IsSimplePath (takeUntilFirst Xx (Ps₀ i)) a b ∧
      ∀ w ∈ takeUntilFirst Xx (Ps₀ i), Xx w → w = b := by
    intro i
    rcases hPs₀_paths i with ⟨a, b₀', ha, hb₀', hp⟩
    rcases takeUntilFirst_last (P := Xx) ⟨b₀', mem_of_lastOpt_eq hp.2.2.2.1, hb₀'⟩ with
      ⟨b, hlst, hbXx, huniq⟩
    exact ⟨a, b, ha, hbXx,
      ⟨takeUntilFirst_ne_nil hp.1, takeUntilFirst_nodup hp.2.1,
       (firstOpt_takeUntilFirst hp.1).trans hp.2.2.1, hlst,
       G'.adjChain_takeUntilFirst Xx hp.2.2.2.2⟩, huniq⟩
  let Ps : Fin k → List (Fin N) := fun i => takeUntilFirst Xx (Ps₀ i)
  let aP : Fin k → Fin N := fun i => Classical.choose (hPs_spec i)
  let bP : Fin k → Fin N := fun i => Classical.choose (Classical.choose_spec (hPs_spec i))
  have haP : ∀ i, A (aP i) := fun i => (Classical.choose_spec (Classical.choose_spec (hPs_spec i))).1
  have hbP : ∀ i, Xx (bP i) := fun i => (Classical.choose_spec (Classical.choose_spec (hPs_spec i))).2.1
  have hPs_sp : ∀ i, G'.IsSimplePath (Ps i) (aP i) (bP i) :=
    fun i => (Classical.choose_spec (Classical.choose_spec (hPs_spec i))).2.2.1
  have hPs_uniq : ∀ i, ∀ w ∈ Ps i, Xx w → w = bP i :=
    fun i => (Classical.choose_spec (Classical.choose_spec (hPs_spec i))).2.2.2
  have hPs_disj : ∀ i j, i ≠ j → ∀ v, v ∈ Ps i → v ∉ Ps j := fun i j hij v hvi hvj =>
    hPs₀_disj i j hij v (takeUntilFirst_subset hvi) (takeUntilFirst_subset hvj)
  have hQs_spec : ∀ j : Fin k, ∃ a b, Xy a ∧ B b ∧
      G'.IsSimplePath (dropUntilLast Xy (Qs₀ j)) a b ∧
      ∀ w ∈ dropUntilLast Xy (Qs₀ j), Xy w → w = a := by
    intro j
    rcases hQs₀_paths j with ⟨a₀', b, ha₀', hb, hp⟩
    rcases dropUntilLast_first (P := Xy) ⟨a₀', mem_of_firstOpt_eq hp.2.2.1, ha₀'⟩ with
      ⟨a, hfst, haXy, huniq⟩
    exact ⟨a, b, haXy, hb,
      ⟨dropUntilLast_ne_nil hp.1, dropUntilLast_nodup hp.2.1,
       hfst, (lastOpt_dropUntilLast hp.1).trans hp.2.2.2.1,
       G'.adjChain_dropUntilLast Xy hp.2.2.2.2⟩, huniq⟩
  let Qs : Fin k → List (Fin N) := fun j => dropUntilLast Xy (Qs₀ j)
  let aQ : Fin k → Fin N := fun j => Classical.choose (hQs_spec j)
  let bQ : Fin k → Fin N := fun j => Classical.choose (Classical.choose_spec (hQs_spec j))
  have haQ : ∀ j, Xy (aQ j) := fun j => (Classical.choose_spec (Classical.choose_spec (hQs_spec j))).1
  have hbQ : ∀ j, B (bQ j) := fun j => (Classical.choose_spec (Classical.choose_spec (hQs_spec j))).2.1
  have hQs_sp : ∀ j, G'.IsSimplePath (Qs j) (aQ j) (bQ j) :=
    fun j => (Classical.choose_spec (Classical.choose_spec (hQs_spec j))).2.2.1
  have hQs_uniq : ∀ j, ∀ w ∈ Qs j, Xy w → w = aQ j :=
    fun j => (Classical.choose_spec (Classical.choose_spec (hQs_spec j))).2.2.2
  have hQs_disj : ∀ i j, i ≠ j → ∀ v, v ∈ Qs i → v ∉ Qs j := fun i j hij v hvi hvj =>
    hQs₀_disj i j hij v (dropUntilLast_subset hvi) (dropUntilLast_subset hvj)
  have hPQ_inter_X : ∀ i j v, v ∈ Ps i → v ∈ Qs j → X v := by
    intro i j v hvP hvQ
    exact Classical.byContradiction fun hnXv => by
      rcases list_split_mem v (Ps i) hvP with ⟨pre₁, post₁, hsp₁⟩
      have hch₁ : G'.AdjChain (pre₁ ++ [v]) := by
        have h' := (hPs_sp i).2.2.2.2
        rw [hsp₁] at h'
        exact G'.adjChain_append_left (pre₁ ++ [v]) post₁ (by simpa [List.append_assoc] using h')
      have hlast_post₁ : lastOpt (v :: post₁) = some (bP i) := by
        have := (hPs_sp i).2.2.2.1
        rw [hsp₁, lastOpt_append_cons] at this
        exact this
      have hbP_tail₁ : bP i ∈ v :: post₁ := mem_of_lastOpt_eq hlast_post₁
      have hmem₁ : ∀ z ∈ pre₁ ++ [v], ¬ X z := by
        intro z hz hXz
        rw [List.mem_append] at hz
        rcases hz with hz | hz
        · have hnd := (hPs_sp i).2.1
          rw [hsp₁] at hnd
          have hne_b : z ≠ bP i := fun heq => (List.nodup_append.mp hnd).2.2 z hz (bP i) hbP_tail₁ heq
          have hz_in : z ∈ Ps i := by rw [hsp₁]; exact List.mem_append_left _ hz
          exact hne_b (hPs_uniq i z hz_in (Or.inl hXz))
        · simp at hz; subst hz; exact hnXv hXz
      have hfst₁ : firstOpt (pre₁ ++ [v]) = some (aP i) := by
        have := (hPs_sp i).2.2.1
        rw [hsp₁] at this
        cases pre₁ with
        | nil => simpa [firstOpt] using this
        | cons _ _ => simpa [firstOpt] using this
      have hreach₁ : G'.ReachIn (fun z => ¬ X z) (aP i) v :=
        G'.reachIn_of_adjChain (pre₁ ++ [v]) (fun z => ¬ X z) hch₁ hmem₁ hfst₁ (lastOpt_snoc pre₁ v)
      have hnaP : ¬ X (aP i) := hmem₁ (aP i) (mem_of_firstOpt_eq hfst₁)
      rcases list_split_mem v (Qs j) hvQ with ⟨pre₂, post₂, hsp₂⟩
      have hch₂ : G'.AdjChain (v :: post₂) := by
        have h' := (hQs_sp j).2.2.2.2
        rw [hsp₂] at h'
        exact G'.adjChain_append_right pre₂ v post₂ h'
      have hfst_pre₂ : firstOpt (pre₂ ++ [v]) = some (aQ j) := by
        have := (hQs_sp j).2.2.1
        rw [hsp₂] at this
        cases pre₂ with
        | nil => simpa [firstOpt] using this
        | cons _ _ => simpa [firstOpt] using this
      have haQ_head₂ : aQ j ∈ pre₂ ++ [v] := mem_of_firstOpt_eq hfst_pre₂
      have hmem₂ : ∀ z ∈ v :: post₂, ¬ X z := by
        intro z hz hXz
        rw [List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact hnXv hXz
        · have hnd := (hQs_sp j).2.1
          rw [hsp₂] at hnd
          have hnd_app : (pre₂ ++ [v] ++ post₂).Nodup := by simpa [List.append_assoc] using hnd
          have hne_a : z ≠ aQ j := fun heq =>
            (List.nodup_append.mp hnd_app).2.2 (aQ j) haQ_head₂ z hz heq.symm
          have hz_in : z ∈ Qs j := by
            rw [hsp₂]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hz)
          exact hne_a (hQs_uniq j z hz_in (Or.inl hXz))
      have hlst₂ : lastOpt (v :: post₂) = some (bQ j) := by
        have := (hQs_sp j).2.2.2.1
        rw [hsp₂, lastOpt_append_cons] at this
        exact this
      have hreach₂ : G'.ReachIn (fun z => ¬ X z) v (bQ j) :=
        G'.reachIn_of_adjChain (v :: post₂) (fun z => ¬ X z) hch₂ hmem₂ rfl hlst₂
      have hnbQ : ¬ X (bQ j) := hmem₂ (bQ j) (mem_of_lastOpt_eq hlst₂)
      exact hXsep (aP i) (bQ j) (haP i) (hbQ j) hnaP hnbQ (G'.reachIn_trans hreach₁ hreach₂)
  have haQ_inj : ∀ j₁ j₂, aQ j₁ = aQ j₂ → j₁ = j₂ := fun j₁ j₂ heq =>
    Classical.byContradiction fun hne =>
      hQs_disj j₁ j₂ hne (aQ j₁) (mem_of_firstOpt_eq (hQs_sp j₁).2.2.1)
        (heq ▸ mem_of_firstOpt_eq (hQs_sp j₂).2.2.1)
  have haQ_surj : ∀ z, Xy z → ∃ j, aQ j = z :=
    surj_of_inj_card_le aQ Xy haQ haQ_inj (by omega)
  have hbP_inj : ∀ i₁ i₂, bP i₁ = bP i₂ → i₁ = i₂ := fun i₁ i₂ heq =>
    Classical.byContradiction fun hne =>
      hPs_disj i₁ i₂ hne (bP i₁) (mem_of_lastOpt_eq (hPs_sp i₁).2.2.2.1)
        (heq ▸ mem_of_lastOpt_eq (hPs_sp i₂).2.2.2.1)
  let tgt : Fin N → Fin N := fun z => if z = x₀ then y₀ else z
  have htgt_Xy : ∀ i, Xy (tgt (bP i)) := by
    intro i
    dsimp only [tgt]
    by_cases hx : bP i = x₀
    · simp only [hx, ite_true]; exact Or.inr rfl
    · simp only [hx, ite_false]
      rcases hbP i with hX | heq
      · exact Or.inl hX
      · exact False.elim (hx heq)
  have htgt_inj : ∀ i₁ i₂, tgt (bP i₁) = tgt (bP i₂) → bP i₁ = bP i₂ := by
    intro i₁ i₂ heq
    dsimp only [tgt] at heq
    by_cases h1 : bP i₁ = x₀ <;> by_cases h2 : bP i₂ = x₀
    · exact h1.trans h2.symm
    · simp only [h1, h2, ite_true, ite_false] at heq
      rcases hbP i₂ with hX | hbad
      · exact False.elim (hnXy (heq ▸ hX))
      · exact False.elim (h2 hbad)
    · simp only [h1, h2, ite_true, ite_false] at heq
      rcases hbP i₁ with hX | hbad
      · exact False.elim (hnXy (heq ▸ hX))
      · exact False.elim (h1 hbad)
    · simp only [h1, h2, ite_false] at heq; exact heq
  let σ : Fin k → Fin k := fun i => Classical.choose (haQ_surj (tgt (bP i)) (htgt_Xy i))
  have hσ_eq : ∀ i, aQ (σ i) = tgt (bP i) :=
    fun i => Classical.choose_spec (haQ_surj (tgt (bP i)) (htgt_Xy i))
  have hσ_inj : ∀ i₁ i₂, σ i₁ = σ i₂ → i₁ = i₂ := by
    intro i₁ i₂ heq
    have h1 : tgt (bP i₁) = tgt (bP i₂) := by rw [← hσ_eq i₁, ← hσ_eq i₂, heq]
    exact hbP_inj i₁ i₂ (htgt_inj i₁ i₂ h1)
  let Rs : Fin k → List (Fin N) := fun i =>
    if bP i = x₀ then Ps i ++ Qs (σ i) else Ps i ++ (Qs (σ i)).tail
  refine ⟨Rs, ?_, ?_⟩
  · intro i
    refine ⟨aP i, bQ (σ i), haP i, hbQ (σ i), ?_⟩
    have hpi := hPs_sp i
    have hqj := hQs_sp (σ i)
    have hpi_ch : G.AdjChain (Ps i) := @adjChain_mono N G' G (fun _ _ h => h.1) _ hpi.2.2.2.2
    have hqj_ch : G.AdjChain (Qs (σ i)) := @adjChain_mono N G' G (fun _ _ h => h.1) _ hqj.2.2.2.2
    by_cases hbx : bP i = x₀
    · simp only [Rs, hbx, ite_true]
      have haQ_eq : aQ (σ i) = y₀ := by simpa [tgt, hbx] using hσ_eq i
      have hdisj_PQ : ∀ v, v ∈ Ps i → v ∉ Qs (σ i) := by
        intro v hvP hvQ
        have hXv := hPQ_inter_X i (σ i) v hvP hvQ
        have hvb := hPs_uniq i v hvP (Or.inl hXv)
        exact hnXx (hbx ▸ hvb ▸ hXv)
      refine ⟨by intro h; have := List.append_eq_nil_iff.mp h; exact hpi.1 this.1,
        List.nodup_append.mpr ⟨hpi.2.1, hqj.2.1, fun x hx y hy hxy => hdisj_PQ x hx (hxy ▸ hy)⟩,
        (firstOpt_append_of_ne_nil (Ps i) (Qs (σ i)) hpi.1).trans hpi.2.2.1,
        (lastOpt_append_ne_nil (Ps i) (Qs (σ i)) hpi.1 hqj.1).trans hqj.2.2.2.1,
        G.adjChain_append_link (Ps i) (Qs (σ i)) hpi.1 hqj.1 hpi_ch hqj_ch (fun u v hu hv => by
          have hu' : u = x₀ := hbx ▸ Option.some.inj (hu.symm.trans hpi.2.2.2.1)
          have hv' : v = y₀ := haQ_eq ▸ Option.some.inj (hv.symm.trans hqj.2.2.1)
          rw [hu', hv']; exact hadj)⟩
    · simp only [Rs, hbx, ite_false]
      have haQ_eq : aQ (σ i) = bP i := by simpa [tgt, hbx] using hσ_eq i
      have hdisj_PQ : ∀ v, v ∈ Ps i → v ∉ (Qs (σ i)).tail := by
        intro v hvP hvQt
        have hvQ : v ∈ Qs (σ i) := List.mem_of_mem_tail hvQt
        have hXv := hPQ_inter_X i (σ i) v hvP hvQ
        have hva := hQs_uniq (σ i) v hvQ (Or.inl hXv)
        exact tail_mem_ne_first hqj.2.1 hqj.2.2.1 hvQt hva
      cases hq_match : Qs (σ i) with
      | nil => exact False.elim (hqj.1 hq_match)
      | cons hd tl =>
        have hhd : hd = aQ (σ i) := by
          have := hqj.2.2.1; rw [hq_match] at this; exact Option.some.inj this
        subst hhd
        cases tl with
        | nil =>
          have hbq_eq : bQ (σ i) = aQ (σ i) := by
            have := hqj.2.2.2.1; rw [hq_match] at this; exact (Option.some.inj this).symm
          have hlast_eq : bQ (σ i) = bP i := hbq_eq.trans haQ_eq
          simp only [List.tail_cons, List.append_nil]
          exact ⟨hpi.1, hpi.2.1, hpi.2.2.1, by rw [hlast_eq]; exact hpi.2.2.2.1, hpi_ch⟩
        | cons t₀ ts =>
          simp only [List.tail_cons]
          have hqj_nd' : (t₀ :: ts).Nodup := by
            have := hqj.2.1; rw [hq_match, List.nodup_cons] at this; exact this.2
          have hqj_ch' : G.AdjChain (t₀ :: ts) := by
            rw [hq_match] at hqj_ch; exact hqj_ch.2
          have hlink : G.adj (bP i) t₀ := by
            rw [hq_match] at hqj_ch; rw [← haQ_eq]; exact hqj_ch.1
          have hlast_eq : lastOpt (t₀ :: ts) = some (bQ (σ i)) := by
            have := hqj.2.2.2.1; rw [hq_match] at this; exact this
          refine ⟨by intro h; have := List.append_eq_nil_iff.mp h; exact hpi.1 this.1,
            List.nodup_append.mpr ⟨hpi.2.1, hqj_nd', fun x hx y hy hxy =>
              hdisj_PQ x hx (by rw [hq_match, List.tail_cons]; exact hxy ▸ hy)⟩,
            (firstOpt_append_of_ne_nil (Ps i) (t₀ :: ts) hpi.1).trans hpi.2.2.1,
            (lastOpt_append_ne_nil (Ps i) (t₀ :: ts) hpi.1 (by simp)).trans hlast_eq,
            G.adjChain_append_link (Ps i) (t₀ :: ts) hpi.1 (by simp) hpi_ch hqj_ch' (fun u v hu hv => by
              have hu' : u = bP i := Option.some.inj (hu.symm.trans hpi.2.2.2.1)
              have hv' : v = t₀ := Option.some.inj hv.symm
              rw [hu', hv']; exact hlink)⟩
  · intro i₁ i₂ hij v hv₁ hv₂
    have hv₁_split : v ∈ Ps i₁ ∨ v ∈ Qs (σ i₁) := by
      dsimp only [Rs] at hv₁
      split at hv₁
      · exact List.mem_append.mp hv₁
      · rcases List.mem_append.mp hv₁ with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_of_mem_tail h)
    have hv₂_split : v ∈ Ps i₂ ∨ v ∈ Qs (σ i₂) := by
      dsimp only [Rs] at hv₂
      split at hv₂
      · exact List.mem_append.mp hv₂
      · rcases List.mem_append.mp hv₂ with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_of_mem_tail h)
    rcases hv₁_split with h1P | h1Q <;> rcases hv₂_split with h2P | h2Q
    · exact hPs_disj i₁ i₂ hij v h1P h2P
    · have hXv := hPQ_inter_X i₁ (σ i₂) v h1P h2Q
      have hv1 : v = bP i₁ := hPs_uniq i₁ v h1P (Or.inl hXv)
      have hv2 : v = tgt (bP i₂) := (hQs_uniq (σ i₂) v h2Q (Or.inl hXv)).trans (hσ_eq i₂)
      have hne_y0 : v ≠ y₀ := fun hy => hnXy (hy ▸ hXv)
      have hne_x0 : bP i₂ ≠ x₀ := by
        intro hx; dsimp only [tgt] at hv2; simp only [hx, ite_true] at hv2; exact hne_y0 hv2
      have hv2' : v = bP i₂ := by dsimp only [tgt] at hv2; simp only [hne_x0, ite_false] at hv2; exact hv2
      exact hij (hbP_inj i₁ i₂ (hv1.symm.trans hv2'))
    · have hXv := hPQ_inter_X i₂ (σ i₁) v h2P h1Q
      have hv2 : v = bP i₂ := hPs_uniq i₂ v h2P (Or.inl hXv)
      have hv1 : v = tgt (bP i₁) := (hQs_uniq (σ i₁) v h1Q (Or.inl hXv)).trans (hσ_eq i₁)
      have hne_y0 : v ≠ y₀ := fun hy => hnXy (hy ▸ hXv)
      have hne_x0 : bP i₁ ≠ x₀ := by
        intro hx; dsimp only [tgt] at hv1; simp only [hx, ite_true] at hv1; exact hne_y0 hv1
      have hv1' : v = bP i₁ := by dsimp only [tgt] at hv1; simp only [hne_x0, ite_false] at hv1; exact hv1
      exact hij (hbP_inj i₁ i₂ (hv1'.symm.trans hv2))
    · exact hQs_disj (σ i₁) (σ i₂) (fun h => hij (hσ_inj i₁ i₂ h)) v h1Q h2Q

/-- **Menger's Theorem (`SGraph.menger_AB`, Göring 2000 proof)**:
If every `A`–`B` vertex separator in `G` has cardinality at least `k`, then `G` contains `k`
pairwise vertex-disjoint simple paths from `A` to `B`. Uses only Lean core axioms. -/
theorem menger_AB : ∀ (m : Nat) (G : SGraph N) (A B : Fin N → Prop) (k : Nat),
    G.edgeCount = m →
    (∀ X, G.IsABSeparator A B X → k ≤ cardFin N X) →
    G.DisjointABPaths A B k := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro G A B k hm hsep
    by_cases h0 : G.edgeCount = 0
    · let X : Fin N → Prop := fun v => A v ∧ B v
      have hXsep : G.IsABSeparator A B X := by
        intro a b ha hb hna _ hr
        cases hr with
        | refl _ => exact hna ⟨ha, hb⟩
        | step _ _ hadj => exact G.no_adj_of_edgeCount_zero h0 _ _ hadj
      have hk_le : k ≤ cardFin N X := hsep X hXsep
      let ls := sFilter X (List.finRange N)
      have hls_len : k ≤ ls.length := by simpa [ls, length_sFilter, cardFin] using hk_le
      have hls_nd : ls.Nodup := nodup_sFilter X (List.nodup_finRange N)
      refine ⟨fun i => [ls[i.1]'(by omega)], ?_, ?_⟩
      · intro i
        have hmem := (mem_sFilter.mp (List.getElem_mem (by omega : i.1 < ls.length))).2
        exact ⟨ls[i.1]'(by omega), ls[i.1]'(by omega), hmem.1, hmem.2,
          ⟨by simp, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, rfl, rfl, trivial⟩⟩
      · intro i j hij v hvi hvj
        simp only [List.mem_singleton] at hvi hvj
        exact hij (Fin.ext (nodup_getElem_inj' hls_nd (by omega) (by omega) (hvi.symm.trans hvj)))
    · have hpos : 0 < finSum N (fun u => cardFin N (fun v => G.adj u v)) := by
        unfold edgeCount at h0; omega
      rcases finSum_exists_pos hpos with ⟨x, hxp⟩
      rcases cardFin_pos_iff.mp hxp with ⟨y, hadj⟩
      let G' := G.delEdge x y
      have hlt : G'.edgeCount < m := hm ▸ G.edgeCount_delEdge_lt hadj
      have ihG' : ∀ A' B', (∀ Z, G'.IsABSeparator A' B' Z → k ≤ cardFin N Z) →
          G'.DisjointABPaths A' B' k :=
        fun A' B' hZ => ih G'.edgeCount hlt G' A' B' k rfl hZ
      by_cases hall : ∀ X, G'.IsABSeparator A B X → k ≤ cardFin N X
      · rcases ihG' A B hall with ⟨Ps, hp, hdisj⟩
        refine ⟨Ps, fun i => ?_, hdisj⟩
        rcases hp i with ⟨a, b, ha, hb, hsp⟩
        exact ⟨a, b, ha, hb, hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1,
          @adjChain_mono N G' G (fun _ _ h => h.1) _ hsp.2.2.2.2⟩
      · have hex : ∃ X, G'.IsABSeparator A B X ∧ cardFin N X < k := by
          exact Classical.byContradiction fun hnone =>
            hall (fun X hX => Classical.byContradiction fun hlt' => hnone ⟨X, hX, by omega⟩)
        rcases hex with ⟨X, hXsep, hXlt⟩
        have hnotG : ¬ G.IsABSeparator A B X := fun hG => by have := hsep X hG; omega
        have hnXx : ¬ X x := by
          intro hXx
          apply hnotG
          intro a b ha hb hna hnb hr
          have hr' : G'.ReachIn (fun v => ¬ X v) a b := by
            clear ha hb hna hnb
            induction hr with
            | refl hv => exact ReachIn.refl hv
            | step hr' hz hadj' ih' =>
              have hnu : ¬ X _ := G.reachIn_snd_mem hr'
              refine ReachIn.step ih' hz ⟨hadj', ?_⟩
              rintro (⟨rfl, _⟩ | ⟨_, rfl⟩)
              · exact hnu hXx
              · exact hz hXx
          exact hXsep a b ha hb hna hnb hr'
        have hnXy : ¬ X y := by
          intro hXy
          apply hnotG
          intro a b ha hb hna hnb hr
          have hr' : G'.ReachIn (fun v => ¬ X v) a b := by
            clear ha hb hna hnb
            induction hr with
            | refl hv => exact ReachIn.refl hv
            | step hr' hz hadj' ih' =>
              have hnu : ¬ X _ := G.reachIn_snd_mem hr'
              refine ReachIn.step ih' hz ⟨hadj', ?_⟩
              rintro (⟨_, rfl⟩ | ⟨rfl, _⟩)
              · exact hz hXy
              · exact hnu hXy
          exact hXsep a b ha hb hna hnb hr'
        have hXcard : cardFin N X = k - 1 := by
          let Xx : Fin N → Prop := fun v => X v ∨ v = x
          have hGsep_x : G.IsABSeparator A B Xx := by
            intro a b ha hb hna hnb hr
            have hr' : G'.ReachIn (fun v => ¬ X v) a b := by
              clear ha hb hna hnb
              induction hr with
              | refl hv => exact ReachIn.refl (fun h => hv (Or.inl h))
              | step hr' hz hadj' ih' =>
                have hnu : ¬ Xx _ := G.reachIn_snd_mem hr'
                refine ReachIn.step ih' (fun h => hz (Or.inl h)) ⟨hadj', ?_⟩
                rintro (⟨rfl, _⟩ | ⟨_, rfl⟩)
                · exact hnu (Or.inr rfl)
                · exact hz (Or.inr rfl)
            exact hXsep a b ha hb (fun h => hna (Or.inl h)) (fun h => hnb (Or.inl h)) hr'
          have hge := hsep Xx hGsep_x
          have hu := cardFin_union_disjoint (P := X) (Q := fun v => v = x) (fun v ⟨h1, h2⟩ => hnXx (h2 ▸ h1))
          rw [cardFin_singleton] at hu
          change cardFin N Xx = cardFin N X + 1 at hu
          omega
        have hk1 : 1 ≤ k := by omega
        have hex_path : ∃ a₀ b₀, A a₀ ∧ B b₀ ∧ ¬ X a₀ ∧ ¬ X b₀ ∧ G.ReachIn (fun v => ¬ X v) a₀ b₀ :=
          Classical.byContradiction fun hnone =>
            hnotG (fun a b ha hb hna hnb hr => hnone ⟨a, b, ha, hb, hna, hnb, hr⟩)
        rcases hex_path with ⟨a₀, b₀, ha₀, hb₀, hna₀, hnb₀, hr₀⟩
        rcases G.exists_simple_path_of_reachIn hr₀ with ⟨p₀, hp₀, hp₀X⟩
        rcases G.adjChain_delEdge_or_split x y p₀ hp₀.2.2.2.2 with hG'ch | ⟨pre₀, post₀, hsp | hsp⟩
        · exact False.elim (hXsep a₀ b₀ ha₀ hb₀ hna₀ hnb₀
            (G'.reachIn_of_adjChain p₀ (fun v => ¬ X v) hG'ch hp₀X hp₀.2.2.1 hp₀.2.2.2.1))
        · subst hsp
          exact goring_step_aux G hsep hadj ihG' hXsep hnXx hnXy hXcard hk1 ha₀ hb₀ hna₀ hnb₀ hp₀ hp₀X
        · subst hsp
          have ihG'_swap : ∀ (A' B' : Fin N → Prop),
              (∀ Z, (G.delEdge y x).IsABSeparator A' B' Z → k ≤ cardFin N Z) →
              (G.delEdge y x).DisjointABPaths A' B' k := by
            rw [delEdge_swap]; exact ihG'
          have hXsep_swap : (G.delEdge y x).IsABSeparator A B X := by
            rw [delEdge_swap]; exact hXsep
          exact goring_step_aux G hsep (G.symm hadj) ihG'_swap hXsep_swap
            hnXy hnXx hXcard hk1 ha₀ hb₀ hna₀ hnb₀ hp₀ hp₀X

theorem menger (G : SGraph N) (A B : Fin N → Prop) (k : Nat)
    (hsep : ∀ X, G.IsABSeparator A B X → k ≤ cardFin N X) :
    G.DisjointABPaths A B k :=
  menger_AB G.edgeCount G A B k rfl hsep

end GoringMenger

/-! ### Menger Fan, Two-Path Cycle, and Cycle Fan-Rerouting -/

section FanAndRerouting
variable {N : Nat}

private theorem subGraph_chain_avoid (G : SGraph N) (P : Fin N → Prop) :
    ∀ l : List (Fin N),
      ({ adj := fun u v => P u ∧ P v ∧ G.adj u v
         symm := fun h => ⟨h.2.1, h.1, G.symm h.2.2⟩
         loopless := fun u h => G.loopless u h.2.2 } : SGraph N).AdjChain l →
      (∀ a, firstOpt l = some a → P a) →
      ∀ z ∈ l, P z
  | [], _, _, _, hm => False.elim (List.not_mem_nil hm)
  | x :: xs, hch, hfst, z, hz => by
    let H : SGraph N := {
      adj := fun u v => P u ∧ P v ∧ G.adj u v
      symm := fun h => ⟨h.2.1, h.1, G.symm h.2.2⟩
      loopless := fun u h => G.loopless u h.2.2
    }
    change H.AdjChain (x :: xs) at hch
    rw [List.mem_cons] at hz
    rcases hz with rfl | hxs
    · exact hfst z rfl
    · cases xs with
      | nil => exact False.elim (List.not_mem_nil hxs)
      | cons y ys =>
        have hch' : H.AdjChain (y :: ys) := hch.2
        have hfst' : ∀ a, firstOpt (y :: ys) = some a → P a := fun a ha => by
          cases ha; exact hch.1.2.1
        exact subGraph_chain_avoid G P (y :: ys) hch' hfst' z hxs

/-- **Menger Fan Theorem (`SGraph.menger_fan`)**:
Given `w` and `B` with `¬ B w`, if every separator `U ⊆ V \ {w}` breaking all `w`–`B`
paths satisfies `r ≤ |U|`, then there is an `r`-fan from `w` to `B` whose paths meet only at `w`
and hit `B` exclusively at their endpoints. -/
theorem menger_fan (G : SGraph N) (w : Fin N) (B : Fin N → Prop) (hnBw : ¬ B w) (r : Nat)
    (hsep : ∀ U : Fin N → Prop, ¬ U w →
      (∀ b, B b → ¬ U b → ¬ G.ReachIn (fun v => ¬ U v) w b) → r ≤ cardFin N U) :
    ∃ Ps : Fin r → List (Fin N),
      (∀ i, ∃ b, Ps i ≠ [] ∧ (Ps i).Nodup ∧ firstOpt (Ps i) = some w ∧ lastOpt (Ps i) = some b ∧
        B b ∧ G.AdjChain (Ps i) ∧ ∀ z ∈ Ps i, B z → z = b) ∧
      (∀ i j, i ≠ j → ∀ z, z ∈ (Ps i).tail → z ∉ (Ps j).tail) := by
  let Gw : SGraph N := {
    adj := fun u v => u ≠ w ∧ v ≠ w ∧ G.adj u v
    symm := fun h => ⟨h.2.1, h.1, G.symm h.2.2⟩
    loopless := fun u h => G.loopless u h.2.2
  }
  let Aw : Fin N → Prop := fun v => G.adj w v
  have hsep_Gw : ∀ X, Gw.IsABSeparator Aw B X → r ≤ cardFin N X := by
    intro X hX
    let U : Fin N → Prop := fun v => v ≠ w ∧ X v
    have hU_le : cardFin N U ≤ cardFin N X := cardFin_mono (fun _ h => h.2)
    have hU_sep : ∀ b, B b → ¬ U b → ¬ G.ReachIn (fun v => ¬ U v) w b := by
      intro b hb _ hr
      rcases G.exists_simple_path_of_reachIn hr with ⟨p, hp, hpU⟩
      cases p with
      | nil => exact hp.1 rfl
      | cons z zs =>
        have hz : z = w := Option.some.inj hp.2.2.1
        subst z
        cases zs with
        | nil =>
          have hbw : w = b := Option.some.inj hp.2.2.2.1
          exact hnBw (hbw ▸ hb)
        | cons u us =>
          have hnw_tail : ∀ y ∈ u :: us, y ≠ w := by
            intro y hy heq
            have : w ∈ u :: us := heq ▸ hy
            exact (List.nodup_cons.mp hp.2.1).1 this
          have hXu_tail : ∀ y ∈ u :: us, ¬ X y := fun y hy hXy =>
            hpU y (List.mem_cons_of_mem w hy) ⟨hnw_tail y hy, hXy⟩
          have hGw_ch : Gw.AdjChain (u :: us) := by
            have hGch : G.AdjChain (u :: us) := hp.2.2.2.2.2
            have hbuild : ∀ (l : List (Fin N)), G.AdjChain l → (∀ y ∈ l, y ≠ w) → Gw.AdjChain l := by
              intro l hl hnw
              induction l with
              | nil => trivial
              | cons a rest ih =>
                cases rest with
                | nil => trivial
                | cons c cs =>
                  refine ⟨⟨hnw a List.mem_cons_self,
                    hnw c (List.mem_cons_of_mem a List.mem_cons_self), hl.1⟩,
                    ih hl.2 (fun y hy => hnw y (List.mem_cons_of_mem a hy))⟩
            exact hbuild (u :: us) hGch hnw_tail
          have hlst : lastOpt (u :: us) = some b := hp.2.2.2.1
          have hna : ¬ X u := hXu_tail u List.mem_cons_self
          have hnb : ¬ X b := hXu_tail b (mem_of_lastOpt_eq hlst)
          exact hX u b hp.2.2.2.2.1 hb hna hnb
            (Gw.reachIn_of_adjChain (u :: us) (fun v => ¬ X v) hGw_ch hXu_tail rfl hlst)
    have hr_U := hsep U (fun h => h.1 rfl) hU_sep
    omega
  rcases Gw.menger Aw B r hsep_Gw with ⟨Qs₀, hQs₀_paths, hQs₀_disj⟩
  have hQ_spec : ∀ i : Fin r, ∃ a b, Aw a ∧ B b ∧
      Gw.IsSimplePath (takeUntilFirst B (Qs₀ i)) a b ∧
      ∀ z ∈ takeUntilFirst B (Qs₀ i), B z → z = b := by
    intro i
    rcases hQs₀_paths i with ⟨a, b₀, ha, hb₀, hp⟩
    rcases takeUntilFirst_last (P := B) ⟨b₀, mem_of_lastOpt_eq hp.2.2.2.1, hb₀⟩ with
      ⟨b, hlst, hbB, huniq⟩
    exact ⟨a, b, ha, hbB,
      ⟨takeUntilFirst_ne_nil hp.1, takeUntilFirst_nodup hp.2.1,
       (firstOpt_takeUntilFirst hp.1).trans hp.2.2.1, hlst,
       Gw.adjChain_takeUntilFirst B hp.2.2.2.2⟩, huniq⟩
  let Qs : Fin r → List (Fin N) := fun i => takeUntilFirst B (Qs₀ i)
  let aOf : Fin r → Fin N := fun i => Classical.choose (hQ_spec i)
  let bOf : Fin r → Fin N := fun i => Classical.choose (Classical.choose_spec (hQ_spec i))
  refine ⟨fun i => w :: Qs i, ?_, ?_⟩
  · intro i
    have hsp := (Classical.choose_spec (Classical.choose_spec (hQ_spec i))).2.2.1
    have haA : G.adj w (aOf i) := (Classical.choose_spec (Classical.choose_spec (hQ_spec i))).1
    have hbB := (Classical.choose_spec (Classical.choose_spec (hQ_spec i))).2.1
    have huniq := (Classical.choose_spec (Classical.choose_spec (hQ_spec i))).2.2.2
    have hnw_Q : w ∉ Qs i := by
      intro hmem
      have ha_ne : aOf i ≠ w := fun heq => G.loopless w (heq ▸ haA)
      have hsub := subGraph_chain_avoid G (fun z => z ≠ w) (Qs i) hsp.2.2.2.2
        (fun a ha => by rw [hsp.2.2.1] at ha; cases ha; exact ha_ne)
      exact hsub w hmem rfl
    have hGch : G.AdjChain (Qs i) := @adjChain_mono N Gw G (fun _ _ h => h.2.2) _ hsp.2.2.2.2
    refine ⟨bOf i, by simp, List.nodup_cons.mpr ⟨hnw_Q, hsp.2.1⟩, rfl,
      by rw [lastOpt_cons_ne_nil w (Qs i) hsp.1]; exact hsp.2.2.2.1, hbB, ?_, ?_⟩
    · cases hq : Qs i with
      | nil => exact False.elim (hsp.1 hq)
      | cons q0 qs =>
        have hq0 : q0 = aOf i := by
          have h1 := hsp.2.2.1; change firstOpt (Qs i) = some (aOf i) at h1
          rw [hq] at h1; exact Option.some.inj h1
        subst hq0
        change G.AdjChain (w :: Qs i)
        rw [hq] at hGch ⊢
        exact ⟨haA, hGch⟩
    · intro z hz hBz
      rw [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact False.elim (hnBw hBz)
      · exact huniq z hz hBz
  · intro i j hij z hzi hzj
    exact hQs₀_disj i j hij z (takeUntilFirst_subset hzi) (takeUntilFirst_subset hzj)

/-- **Two-Path Cycle Theorem (`SGraph.menger_two_paths_of_nonadj`)**:
If `u ≠ v`, `¬ G.adj u v`, `u` reaches `v`, and no single vertex `z ∉ {u, v}` separates
`u` from `v`, then there is a simple cycle in `G` passing through both `u` and `v`. -/
theorem menger_two_paths_of_nonadj (G : SGraph N) {u v : Fin N}
    (huv : u ≠ v) (hnadj : ¬ G.adj u v)
    (hreach0 : G.ReachIn (fun _ => True) u v)
    (hconn : ∀ z : Fin N, z ≠ u → z ≠ v → G.ReachIn (fun x => x ≠ z) u v) :
    ∃ C : G.SimpleCycle, u ∈ C.verts ∧ v ∈ C.verts := by
  have hz0_ex : ∃ z₀ : Fin N, z₀ ≠ u ∧ z₀ ≠ v := by
    rcases G.exists_simple_path_of_reachIn hreach0 with ⟨p₀, hp₀, _⟩
    cases p₀ with
    | nil => exact False.elim (hp₀.1 rfl)
    | cons a as =>
      have ha : a = u := Option.some.inj hp₀.2.2.1
      subst a
      cases as with
      | nil =>
        have hvu : u = v := Option.some.inj hp₀.2.2.2.1
        exact False.elim (huv hvu)
      | cons x xs =>
        cases xs with
        | nil =>
          have hxv : x = v := Option.some.inj hp₀.2.2.2.1
          subst x
          exact False.elim (hnadj hp₀.2.2.2.2.1)
        | cons y ys =>
          have hnd := hp₀.2.1
          have hxu : x ≠ u := fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_cons_self)
          have hxv : x ≠ v := by
            intro heq
            have hl : lastOpt (x :: y :: ys) = some v := hp₀.2.2.2.1
            have hv_in : v ∈ y :: ys := mem_of_lastOpt_eq hl
            have hx_in : x ∈ y :: ys := heq ▸ hv_in
            exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 hx_in
          exact ⟨x, hxu, hxv⟩
  rcases hz0_ex with ⟨z₀, hz₀u, hz₀v⟩
  let Guv : SGraph N := {
    adj := fun a b => a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v ∧ G.adj a b
    symm := fun h => ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, G.symm h.2.2.2.2⟩
    loopless := fun a h => G.loopless a h.2.2.2.2
  }
  let Au : Fin N → Prop := fun x => G.adj u x
  let Bv : Fin N → Prop := fun x => G.adj v x
  have hsep : ∀ X, Guv.IsABSeparator Au Bv X → 2 ≤ cardFin N X := by
    intro X hX
    exact Classical.byContradiction fun hlt => by
      have hex_z : ∃ z : Fin N, z ≠ u ∧ z ≠ v ∧ ∀ x, x ≠ u → x ≠ v → X x → x = z := by
        by_cases hXuv : ∃ w, X w ∧ w ≠ u ∧ w ≠ v
        · rcases hXuv with ⟨w, hXw, hwu, hwv⟩
          refine ⟨w, hwu, hwv, fun x _ _ hXx => Classical.byContradiction fun hne => by
            have hle2 : 2 ≤ cardFin N X := by
              have h1 := cardFin_union_disjoint (P := fun y => y = w) (Q := fun y => y = x)
                (fun y ⟨h1, h2⟩ => hne (h2.symm.trans h1))
              rw [cardFin_singleton, cardFin_singleton] at h1
              have hm : cardFin N (fun y => y = w ∨ y = x) ≤ cardFin N X :=
                cardFin_mono (fun y hy => hy.elim (fun h => h ▸ hXw) (fun h => h ▸ hXx))
              omega
            omega⟩
        · exact ⟨z₀, hz₀u, hz₀v, fun x hxu hxv hXx => False.elim (hXuv ⟨x, hXx, hxu, hxv⟩)⟩
      rcases hex_z with ⟨z, hzu, hzv, hz_uniq⟩
      rcases G.exists_simple_path_of_reachIn (hconn z hzu hzv) with ⟨p, hp, hpz⟩
      cases p with
      | nil => exact hp.1 rfl
      | cons a₀ as =>
        have ha₀ : a₀ = u := Option.some.inj hp.2.2.1
        subst a₀
        cases as with
        | nil =>
          have hvu : u = v := Option.some.inj hp.2.2.2.1
          exact huv hvu
        | cons x₀ xs =>
          cases xs with
          | nil =>
            have hx₀v : x₀ = v := Option.some.inj hp.2.2.2.1
            subst x₀
            exact hnadj hp.2.2.2.2.1
          | cons y₀ ys =>
            let mid := (x₀ :: y₀ :: ys).dropLast
            have hmid_ne : mid ≠ [] := by simp [mid]
            have hsnoc : x₀ :: y₀ :: ys = mid ++ [v] :=
              dropLast_snoc_last (x₀ :: y₀ :: ys) (by simp) v hp.2.2.2.1
            have hmid_sub_u : ∀ w ∈ mid, w ≠ u := by
              intro w hw heq
              have hu_in : u ∈ mid := heq ▸ hw
              have hmem : u ∈ x₀ :: y₀ :: ys := hsnoc ▸ List.mem_append_left [v] hu_in
              exact (List.nodup_cons.mp hp.2.1).1 hmem
            have hmid_sub_v : ∀ w ∈ mid, w ≠ v := by
              intro w hw heq
              have hv_in : v ∈ mid := heq ▸ hw
              have hnd := (List.nodup_cons.mp hp.2.1).2
              rw [hsnoc, List.nodup_append] at hnd
              exact hnd.2.2 v hv_in v List.mem_cons_self rfl
            have hmid_avoid_X : ∀ w ∈ mid, ¬ X w := by
              intro w hw hXw
              have hne_z : w ≠ z := hpz w (List.mem_cons_of_mem u (hsnoc ▸ List.mem_append_left [v] hw))
              exact hne_z (hz_uniq w (hmid_sub_u w hw) (hmid_sub_v w hw) hXw)
            have hmid_Gch : G.AdjChain mid := by
              have hch : G.AdjChain (x₀ :: y₀ :: ys) := hp.2.2.2.2.2
              rw [hsnoc] at hch
              exact G.adjChain_append_left mid [v] hch
            have hmid_Guv : Guv.AdjChain mid := by
              have hch_all : ∀ l : List (Fin N), G.AdjChain l →
                  (∀ w ∈ l, w ≠ u ∧ w ≠ v) → Guv.AdjChain l := by
                intro l hl hne
                induction l with
                | nil => trivial
                | cons c cs ihc =>
                  cases cs with
                  | nil => trivial
                  | cons d ds =>
                    refine ⟨⟨(hne c List.mem_cons_self).1, (hne c List.mem_cons_self).2,
                      (hne d (List.mem_cons_of_mem c List.mem_cons_self)).1,
                      (hne d (List.mem_cons_of_mem c List.mem_cons_self)).2, hl.1⟩,
                      ihc hl.2 (fun w hw => hne w (List.mem_cons_of_mem c hw))⟩
              exact hch_all mid hmid_Gch (fun w hw => ⟨hmid_sub_u w hw, hmid_sub_v w hw⟩)
            have hfst_mid : firstOpt mid = some x₀ := by
              have hl : mid = x₀ :: (y₀ :: ys).dropLast := by simp [mid]
              rw [hl]; rfl
            have ha_Au : Au x₀ := hp.2.2.2.2.1
            have hlst_mid_ex : ∃ b₀, lastOpt mid = some b₀ := ⟨_, lastOpt_getLast mid hmid_ne⟩
            rcases hlst_mid_ex with ⟨b₀, hlst_mid⟩
            have hb_Bv : Bv b₀ := by
              have hch : G.AdjChain (mid ++ [v]) := by rw [← hsnoc]; exact hp.2.2.2.2.2
              have hadj_snoc : ∀ (l : List (Fin N)) (b : Fin N), l ≠ [] →
                  G.AdjChain (l ++ [v]) → lastOpt l = some b → G.adj b v := by
                intro l b hlne hcl hlb
                induction l with
                | nil => exact False.elim (hlne rfl)
                | cons a as ihl =>
                  cases as with
                  | nil => simp only [lastOpt] at hlb; cases hlb; exact hcl.1
                  | cons a₁ as' => exact ihl (by simp) hcl.2 hlb
              exact G.symm (hadj_snoc mid b₀ hmid_ne hch hlst_mid)
            have hnaX : ¬ X x₀ := hmid_avoid_X x₀ (mem_of_firstOpt_eq hfst_mid)
            have hnbX : ¬ X b₀ := hmid_avoid_X b₀ (mem_of_lastOpt_eq hlst_mid)
            exact hX x₀ b₀ ha_Au hb_Bv hnaX hnbX
              (Guv.reachIn_of_adjChain mid (fun w => ¬ X w) hmid_Guv hmid_avoid_X hfst_mid hlst_mid)
  rcases Guv.menger Au Bv 2 hsep with ⟨Ps, hPpaths, hPdisj⟩
  rcases hPpaths 0 with ⟨a₀, b₀, ha₀, hb₀, hp₀⟩
  rcases hPpaths 1 with ⟨a₁, b₁, ha₁, hb₁, hp₁⟩
  have hGuv_avoid : ∀ l : List (Fin N), Guv.AdjChain l →
      (∀ a, firstOpt l = some a → a ≠ u ∧ a ≠ v) → ∀ x ∈ l, x ≠ u ∧ x ≠ v := by
    intro l hch hfst x hx
    induction l with
    | nil => exact False.elim (List.not_mem_nil hx)
    | cons a as ihl =>
      rw [List.mem_cons] at hx
      rcases hx with rfl | hxs
      · exact hfst _ rfl
      · cases as with
        | nil => exact False.elim (List.not_mem_nil hxs)
        | cons b bs =>
          exact ihl hch.2 (fun z hz => by cases hz; exact ⟨hch.1.2.2.1, hch.1.2.2.2.1⟩) hxs
  have hP0_uv : ∀ x ∈ Ps 0, x ≠ u ∧ x ≠ v :=
    hGuv_avoid (Ps 0) hp₀.2.2.2.2 fun a ha => by
      rw [hp₀.2.2.1] at ha; cases ha
      exact ⟨fun heq => by subst heq; exact G.loopless _ ha₀,
             fun heq => by rw [← heq] at hnadj; exact hnadj ha₀⟩
  have hP1_uv : ∀ x ∈ Ps 1, x ≠ u ∧ x ≠ v :=
    hGuv_avoid (Ps 1) hp₁.2.2.2.2 fun a ha => by
      rw [hp₁.2.2.1] at ha; cases ha
      exact ⟨fun heq => by subst heq; exact G.loopless _ ha₁,
             fun heq => by rw [← heq] at hnadj; exact hnadj ha₁⟩
  let part1 := u :: Ps 0
  let part2 := v :: (Ps 1).reverse
  let verts := part1 ++ part2
  have hlen1 : 2 ≤ part1.length := by
    cases h0 : Ps 0 with
    | nil => exact False.elim (hp₀.1 h0)
    | cons _ _ => simp [part1, h0]
  have hlen2 : 2 ≤ part2.length := by
    cases h1 : (Ps 1).reverse with
    | nil => exact False.elim (hp₁.reverse.1 h1)
    | cons _ _ => simp [part2, h1]
  have hverts_len : 3 ≤ verts.length := by simp only [verts, List.length_append]; omega
  have hnd1 : part1.Nodup :=
    List.nodup_cons.mpr ⟨fun hu => (hP0_uv u hu).1 rfl, hp₀.2.1⟩
  have hnd2 : part2.Nodup :=
    List.nodup_cons.mpr ⟨fun hv => (hP1_uv v (List.mem_reverse.mp hv)).2 rfl, nodup_reverse' hp₁.2.1⟩
  have h01 : (0 : Fin 2) ≠ 1 := fun h => by have : (0 : Nat) = 1 := congrArg Fin.val h; omega
  have hverts_nd : verts.Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd1, hnd2, fun x hx y hy hxy => ?_⟩
    subst hxy
    simp only [part1, part2, List.mem_cons, List.mem_reverse] at hx hy
    rcases hx with rfl | hx0 <;> rcases hy with heq | hy1
    · exact huv heq
    · exact (hP1_uv x hy1).1 rfl
    · exact (hP0_uv x hx0).2 heq
    · exact hPdisj 0 1 h01 x hx0 hy1
  have hp0_Gch : G.AdjChain (Ps 0) := @adjChain_mono N Guv G (fun _ _ h => h.2.2.2.2) _ hp₀.2.2.2.2
  have hp1_Gch : G.AdjChain (Ps 1).reverse :=
    G.adjChain_reverse (Ps 1) (@adjChain_mono N Guv G (fun _ _ h => h.2.2.2.2) _ hp₁.2.2.2.2)
  have hch1 : G.AdjChain part1 := by
    cases h0 : Ps 0 with
    | nil => exact False.elim (hp₀.1 h0)
    | cons hd tl =>
      have hhd : hd = a₀ := by have := hp₀.2.2.1; rw [h0] at this; exact Option.some.inj this
      dsimp only [part1]
      rw [h0] at hp0_Gch ⊢
      rw [hhd]
      exact ⟨ha₀, hhd ▸ hp0_Gch⟩
  have hch2 : G.AdjChain part2 := by
    cases h1 : (Ps 1).reverse with
    | nil => exact False.elim (hp₁.reverse.1 h1)
    | cons hd tl =>
      have hhd : hd = b₁ := by have := hp₁.reverse.2.2.1; rw [h1] at this; exact Option.some.inj this
      dsimp only [part2]
      rw [h1] at hp1_Gch ⊢
      rw [hhd]
      exact ⟨hb₁, hhd ▸ hp1_Gch⟩
  have hverts_ch : G.AdjChain verts := by
    apply G.adjChain_append_link part1 part2 (by simp [part1]) (by simp [part2]) hch1 hch2
    intro x y hx hy
    have hx' : x = b₀ := by
      have hl : lastOpt part1 = some b₀ := by
        dsimp only [part1]; rw [lastOpt_cons_ne_nil u (Ps 0) hp₀.1]; exact hp₀.2.2.2.1
      exact Option.some.inj (hx.symm.trans hl)
    have hy' : y = v := Option.some.inj hy.symm
    rw [hx', hy']
    exact G.symm hb₀
  have hwrap : G.adj (verts[verts.length - 1]'(by omega)) (verts[0]'(by omega)) := by
    have hfst : firstOpt verts = some u := by
      rw [firstOpt_append_of_ne_nil part1 part2 (by simp [part1])]; rfl
    have hlst : lastOpt verts = some a₁ := by
      rw [lastOpt_append_ne_nil part1 part2 (by simp [part1]) (by simp [part2])]
      dsimp only [part2]
      rw [lastOpt_cons_ne_nil v (Ps 1).reverse hp₁.reverse.1]
      exact hp₁.reverse.2.2.2.1
    have hne_v : verts ≠ [] := List.ne_nil_of_length_pos (by omega)
    have h0 := firstOpt_get0 verts hne_v
    have hl := lastOpt_getLast verts hne_v
    have h0_eq : verts[0]'(by omega) = u := Option.some.inj (h0.symm.trans hfst)
    have hl_eq : verts[verts.length - 1]'(by omega) = a₁ := Option.some.inj (hl.symm.trans hlst)
    rw [h0_eq, hl_eq]
    exact G.symm ha₁
  let C := G.simpleCycleOfChain verts hverts_len hverts_nd hverts_ch hwrap
  refine ⟨C, ?_, ?_⟩
  · change u ∈ verts; simp [verts, part1]
  · change v ∈ verts; simp [verts, part2]

/-! ### Cycle Fan-Rerouting (`SGraph.fan_reroute_cycle`) -/

private def insertFinBy {r : Nat} (f : Fin r → Nat) (x : Fin r) : List (Fin r) → List (Fin r)
  | [] => [x]
  | y :: ys => if f x ≤ f y then x :: y :: ys else y :: insertFinBy f x ys

private def sortFinBy {r : Nat} (f : Fin r → Nat) : List (Fin r) → List (Fin r)
  | [] => []
  | x :: xs => insertFinBy f x (sortFinBy f xs)

private def ListOrderedBy {α : Type _} (f : α → Nat) : List α → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, f x ≤ f y) ∧ ListOrderedBy f xs

private theorem mem_insertFinBy {r : Nat} (f : Fin r → Nat) (x y : Fin r) :
    ∀ l : List (Fin r), y ∈ insertFinBy f x l ↔ y = x ∨ y ∈ l
  | [] => by simp [insertFinBy]
  | z :: zs => by
    dsimp only [insertFinBy]
    split
    · simp [List.mem_cons]
    · simp only [List.mem_cons, mem_insertFinBy f x y zs]
      exact ⟨fun h => h.elim (fun h1 => Or.inr (Or.inl h1)) (fun h2 => h2.elim Or.inl (fun h3 => Or.inr (Or.inr h3))),
             fun h => h.elim (fun h1 => Or.inr (Or.inl h1)) (fun h2 => h2.elim Or.inl (fun h3 => Or.inr (Or.inr h3)))⟩

private theorem length_insertFinBy {r : Nat} (f : Fin r → Nat) (x : Fin r) :
    ∀ l : List (Fin r), (insertFinBy f x l).length = l.length + 1
  | [] => rfl
  | z :: zs => by
    dsimp only [insertFinBy]
    split
    · simp
    · simp [length_insertFinBy f x zs]

private theorem nodup_insertFinBy {r : Nat} (f : Fin r → Nat) (x : Fin r) :
    ∀ {l : List (Fin r)}, x ∉ l → l.Nodup → (insertFinBy f x l).Nodup
  | [], _, _ => List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | z :: _, hnx, hnd => by
    rw [List.nodup_cons] at hnd
    have hx_ne : x ≠ z := fun heq => hnx (heq ▸ List.mem_cons_self)
    have hnx' : x ∉ _ := fun hm => hnx (List.mem_cons_of_mem z hm)
    dsimp only [insertFinBy]
    split
    · exact List.nodup_cons.mpr ⟨hnx, List.nodup_cons.mpr hnd⟩
    · refine List.nodup_cons.mpr ⟨?_, nodup_insertFinBy f x hnx' hnd.2⟩
      intro hm; rw [mem_insertFinBy] at hm
      exact hm.elim (fun h => hx_ne h.symm) hnd.1

private theorem ordered_insertFinBy {r : Nat} (f : Fin r → Nat) (x : Fin r) :
    ∀ {l : List (Fin r)}, ListOrderedBy f l → ListOrderedBy f (insertFinBy f x l)
  | [], _ => ⟨fun _ h => False.elim (List.not_mem_nil h), trivial⟩
  | z :: zs, ⟨hz, hzs⟩ => by
    dsimp only [insertFinBy]
    split
    · rename_i hle
      refine ⟨fun y hy => ?_, ⟨hz, hzs⟩⟩
      rw [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hle
      · exact Nat.le_trans hle (hz y hy)
    · rename_i hgt
      refine ⟨fun y hy => ?_, ordered_insertFinBy f x hzs⟩
      rw [mem_insertFinBy] at hy
      rcases hy with rfl | hy
      · omega
      · exact hz y hy

private theorem sortFinBy_spec {r : Nat} (f : Fin r → Nat) (l : List (Fin r)) (hl : l.Nodup) :
    (sortFinBy f l).length = l.length ∧
    (sortFinBy f l).Nodup ∧
    (∀ x, x ∈ sortFinBy f l ↔ x ∈ l) ∧
    ListOrderedBy f (sortFinBy f l) := by
  induction l with
  | nil => exact ⟨rfl, List.nodup_nil, fun _ => Iff.rfl, trivial⟩
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    rcases ih hl.2 with ⟨hlen, hnd, hmem, hord⟩
    refine ⟨?_, ?_, ?_, ordered_insertFinBy f x hord⟩
    · dsimp only [sortFinBy]; rw [length_insertFinBy, hlen]; rfl
    · exact nodup_insertFinBy f x (fun h => hl.1 ((hmem x).mp h)) hnd
    · intro y; dsimp only [sortFinBy]; rw [mem_insertFinBy, hmem, List.mem_cons]

private theorem listOrderedBy_getElem_le {α : Type _} (f : α → Nat) :
    ∀ {l : List α}, ListOrderedBy f l → ∀ {i j} (hi : i < l.length) (hj : j < l.length),
      i ≤ j → f (l[i]'hi) ≤ f (l[j]'hj)
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, _, 0, 0, _, _, _ => Nat.le_refl _
  | _ :: _, ⟨hhead, _⟩, 0, j + 1, _, hj, _ =>
    hhead _ (List.getElem_mem (Nat.lt_of_succ_lt_succ hj))
  | _ :: _, _, i + 1, 0, _, _, hij => by omega
  | _ :: _, ⟨_, htail⟩, i + 1, j + 1, hi, hj, hij =>
    listOrderedBy_getElem_le f htail (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (by omega)

/-- **Cycle Fan-Rerouting (`SGraph.fan_reroute_cycle_full`)**:
Given a simple cycle `C`, a vertex subset `Q0 ⊆ V(C)` of cardinality `s ≥ 1`, an outside
vertex `w ∉ V(C)`, and an `(s + 1)`-fan from `w` to `V(C)` whose paths meet only at `w`
and hit `V(C)` solely at their endpoints, constructs a new simple cycle `C'` containing
all of `Q0 ∪ {w}` as well as both chosen fan endpoints `i ≠ j`. -/
theorem fan_reroute_cycle_full (G : SGraph N) (C : G.SimpleCycle) (Q0 : Fin N → Prop)
    (hQC : ∀ q, Q0 q → q ∈ C.verts) (s : Nat) (hs1 : 1 ≤ s) (hQcard : cardFin N Q0 = s)
    (w : Fin N) (hnwC : w ∉ C.verts)
    (Ps : Fin (s + 1) → List (Fin N))
    (hP_spec : ∀ i, ∃ b, Ps i ≠ [] ∧ (Ps i).Nodup ∧ firstOpt (Ps i) = some w ∧
      lastOpt (Ps i) = some b ∧ b ∈ C.verts ∧ G.AdjChain (Ps i) ∧
      ∀ z ∈ Ps i, z ∈ C.verts → z = b)
    (hP_disj : ∀ i j, i ≠ j → ∀ z, z ∈ (Ps i).tail → z ∉ (Ps j).tail) :
    ∃ C' : G.SimpleCycle, w ∈ C'.verts ∧ (∀ q, Q0 q → q ∈ C'.verts) ∧
      ∃ i j : Fin (s + 1), i ≠ j ∧
        (∀ b, lastOpt (Ps i) = some b → b ∈ C'.verts) ∧
        (∀ b, lastOpt (Ps j) = some b → b ∈ C'.verts) := by
  let L := C.verts.length
  let bOf : Fin (s + 1) → Fin N := fun i => Classical.choose (hP_spec i)
  have hb_spec : ∀ i, Ps i ≠ [] ∧ (Ps i).Nodup ∧ firstOpt (Ps i) = some w ∧
      lastOpt (Ps i) = some (bOf i) ∧ bOf i ∈ C.verts ∧ G.AdjChain (Ps i) ∧
      ∀ z ∈ Ps i, z ∈ C.verts → z = bOf i := fun i => Classical.choose_spec (hP_spec i)
  have hb_inj : ∀ i j, bOf i = bOf j → i = j := by
    intro i j heq
    exact Classical.byContradiction fun hij => by
      have hb_in_tail : ∀ k, bOf k ∈ (Ps k).tail := by
        intro k
        have hsp := hb_spec k
        have hbw : bOf k ≠ w := fun he => hnwC (he ▸ hsp.2.2.2.2.1)
        cases hp : Ps k with
        | nil => exact False.elim (hsp.1 hp)
        | cons x xs =>
          have hx : x = w := by have := hsp.2.2.1; rw [hp] at this; exact Option.some.inj this
          subst x
          have hmem : bOf k ∈ w :: xs := hp ▸ mem_of_lastOpt_eq hsp.2.2.2.1
          rw [List.mem_cons] at hmem
          exact hmem.resolve_left hbw
      exact hP_disj i j hij (bOf i) (hb_in_tail i) (heq ▸ hb_in_tail j)
  have hpos_ex : ∀ i : Fin (s + 1), ∃ p : Fin L, C.verts[p.1]'p.2 = bOf i := fun i => by
    rcases List.mem_iff_getElem.mp (hb_spec i).2.2.2.2.1 with ⟨idx, hidx, heq⟩
    exact ⟨⟨idx, hidx⟩, heq⟩
  let pos : Fin (s + 1) → Fin L := fun i => Classical.choose (hpos_ex i)
  have hpos_eq : ∀ i, C.verts[(pos i).1]'(pos i).2 = bOf i := fun i => Classical.choose_spec (hpos_ex i)
  have hpos_inj : ∀ i j, pos i = pos j → i = j := fun i j heq =>
    hb_inj i j (by rw [← hpos_eq i, ← hpos_eq j, heq])
  let r := s + 1
  have hr2 : 2 ≤ r := by omega
  let posNat : Fin r → Nat := fun i => (pos i).1
  let sorted := sortFinBy posNat (List.finRange r)
  rcases sortFinBy_spec posNat (List.finRange r) (List.nodup_finRange r) with
    ⟨hsort_len, hsort_nd, _, hsort_ord⟩
  rw [List.length_finRange] at hsort_len
  let π : Fin r → Fin r := fun k => sorted[k.1]'(by rw [hsort_len]; exact k.2)
  have hπ_inj : ∀ k₁ k₂, π k₁ = π k₂ → k₁ = k₂ := fun k₁ k₂ heq =>
    Fin.ext (nodup_getElem_inj' hsort_nd (by rw [hsort_len]; exact k₁.2) (by rw [hsort_len]; exact k₂.2) heq)
  have hπ_ord : ∀ k₁ k₂ : Fin r, k₁.1 < k₂.1 → (pos (π k₁)).1 < (pos (π k₂)).1 := by
    intro k₁ k₂ hlt
    have hle := listOrderedBy_getElem_le posNat hsort_ord
      (by rw [hsort_len]; exact k₁.2) (by rw [hsort_len]; exact k₂.2) (Nat.le_of_lt hlt)
    change (pos (π k₁)).1 ≤ (pos (π k₂)).1 at hle
    have hne : (pos (π k₁)).1 ≠ (pos (π k₂)).1 := fun heq => by
      have := hπ_inj k₁ k₂ (hpos_inj (π k₁) (π k₂) (Fin.ext heq))
      omega
    omega
  have hπ_mono : ∀ k₁ k₂ : Fin r, k₁.1 ≤ k₂.1 → (pos (π k₁)).1 ≤ (pos (π k₂)).1 := by
    intro k₁ k₂ hle
    by_cases heq : k₁.1 = k₂.1
    · have hk : k₁ = k₂ := Fin.ext heq; rw [hk]
      exact Nat.le_refl _
    · exact Nat.le_of_lt (hπ_ord k₁ k₂ (by omega))
  let nextIdx (k : Fin r) : Fin r := ⟨(k.1 + 1) % r, Nat.mod_lt _ (by omega)⟩
  let InOpenArc (k : Fin r) (t : Fin L) : Prop :=
    if k.1 + 1 < r then (pos (π k)).1 < t.1 ∧ t.1 < (pos (π (nextIdx k))).1
    else (pos (π k)).1 < t.1 ∨ t.1 < (pos (π (nextIdx k))).1
  have hArc_disj : ∀ (t : Fin L) (k₁ k₂ : Fin r), InOpenArc k₁ t → InOpenArc k₂ t → k₁ = k₂ := by
    intro t k₁ k₂ hk₁ hk₂
    dsimp only [InOpenArc] at hk₁ hk₂
    by_cases h1 : k₁.1 + 1 < r <;> by_cases h2 : k₂.1 + 1 < r
    · have hnxt1 : nextIdx k₁ = ⟨k₁.1 + 1, h1⟩ := Fin.ext (Nat.mod_eq_of_lt h1)
      have hnxt2 : nextIdx k₂ = ⟨k₂.1 + 1, h2⟩ := Fin.ext (Nat.mod_eq_of_lt h2)
      simp only [h1, ite_true, hnxt1] at hk₁
      simp only [h2, ite_true, hnxt2] at hk₂
      by_cases hlt12 : k₁.1 < k₂.1
      · have hm := hπ_mono ⟨k₁.1 + 1, h1⟩ k₂ hlt12; omega
      · by_cases hlt21 : k₂.1 < k₁.1
        · have hm := hπ_mono ⟨k₂.1 + 1, h2⟩ k₁ hlt21; omega
        · exact Fin.ext (by omega)
    · have hnxt1 : nextIdx k₁ = ⟨k₁.1 + 1, h1⟩ := Fin.ext (Nat.mod_eq_of_lt h1)
      have hnxt2 : nextIdx k₂ = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp only [nextIdx]; rw [show k₂.1 + 1 = r by omega, Nat.mod_self])
      simp only [h1, ite_true, hnxt1] at hk₁
      simp only [h2, ite_false, hnxt2] at hk₂
      have hm1 := hπ_mono ⟨0, by omega⟩ k₁ (Nat.zero_le _)
      have hm2 := hπ_mono ⟨k₁.1 + 1, h1⟩ k₂ (by omega)
      omega
    · have hnxt1 : nextIdx k₁ = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp only [nextIdx]; rw [show k₁.1 + 1 = r by omega, Nat.mod_self])
      have hnxt2 : nextIdx k₂ = ⟨k₂.1 + 1, h2⟩ := Fin.ext (Nat.mod_eq_of_lt h2)
      simp only [h1, ite_false, hnxt1] at hk₁
      simp only [h2, ite_true, hnxt2] at hk₂
      have hm1 := hπ_mono ⟨0, by omega⟩ k₂ (Nat.zero_le _)
      have hm2 := hπ_mono ⟨k₂.1 + 1, h2⟩ k₁ (by omega)
      omega
    · exact Fin.ext (by omega)
  have hQ0_L_le : cardFin L (fun t => Q0 (C.verts[t.1]'t.2)) ≤ s := by
    have h1 : cardFin L (fun t => Q0 (C.verts[t.1]'t.2)) ≤ cardFin N Q0 := by
      apply cardFin_le_of_inj (fun t : Fin L => C.verts[t.1]'t.2)
      · intro _ h; exact h
      · intro t₁ _ t₂ _ heq
        exact Fin.ext (nodup_getElem_inj' C.nodup t₁.2 t₂.2 heq)
    omega
  have hsum_le : finSum r (fun k => cardFin L (fun t => Q0 (C.verts[t.1]'t.2) ∧ InOpenArc k t)) ≤ s := by
    have hs := finSum_card_disjoint (List.finRange L) (fun t => Q0 (C.verts[t.1]'t.2)) r InOpenArc
      (fun t _ k₁ k₂ => hArc_disj t k₁ k₂)
    change finSum r (fun k => cardFin L (fun t => Q0 (C.verts[t.1]'t.2) ∧ InOpenArc k t)) =
        cardFin L (fun t => Q0 (C.verts[t.1]'t.2) ∧ ∃ k : Fin r, InOpenArc k t) at hs
    have hmono := cardFin_mono (n := L)
      (P := fun t => Q0 (C.verts[t.1]'t.2) ∧ ∃ k : Fin r, InOpenArc k t)
      (Q := fun t => Q0 (C.verts[t.1]'t.2)) (fun _ h => h.1)
    omega
  have hex_free : ∃ k₀ : Fin r, ∀ t : Fin L, InOpenArc k₀ t → ¬ Q0 (C.verts[t.1]'t.2) := by
    exact Classical.byContradiction fun hnone => by
      have hpos : ∀ k : Fin r, 1 ≤ cardFin L (fun t => Q0 (C.verts[t.1]'t.2) ∧ InOpenArc k t) := by
        intro k
        exact cardFin_pos_iff.mpr (Classical.byContradiction fun hn =>
          hnone ⟨k, fun t ht hQ => hn ⟨t, hQ, ht⟩⟩)
      have hpig := finSum_pigeonhole_ge hpos
      omega
  rcases hex_free with ⟨k₀, hk₀_free⟩
  let k₁ := nextIdx k₀
  let idxA := (pos (π k₀)).1
  let idxB := (pos (π k₁)).1
  let pA := Ps (π k₀)
  let pB := Ps (π k₁)
  have hk_ne : k₀ ≠ k₁ := by
    intro heq
    have hval : k₀.1 = (k₀.1 + 1) % r := congrArg Fin.val heq
    by_cases hlt : k₀.1 + 1 < r
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have : k₀.1 + 1 = r := by omega
      rw [this, Nat.mod_self] at hval; omega
  have hπ_ne : π k₀ ≠ π k₁ := fun h => hk_ne (hπ_inj k₀ k₁ h)
  let arc : List (Fin N) :=
    if k₀.1 + 1 < r then C.verts.drop idxB ++ C.verts.take (idxA + 1)
    else (C.verts.drop idxB).take (idxA - idxB + 1)
  have harc_mem_C : ∀ z ∈ arc, z ∈ C.verts := by
    intro z hz
    dsimp only [arc] at hz
    split at hz
    · rcases List.mem_append.mp hz with h | h
      · exact List.mem_of_mem_drop h
      · exact List.mem_of_mem_take h
    · exact List.mem_of_mem_drop (List.mem_of_mem_take hz)
  have harc_nd : arc.Nodup := by
    dsimp only [arc]
    by_cases hlt : k₀.1 + 1 < r
    · simp only [hlt, ite_true]
      have hnxt : k₁ = ⟨k₀.1 + 1, hlt⟩ := Fin.ext (Nat.mod_eq_of_lt hlt)
      have hidx_lt : idxA < idxB := hπ_ord k₀ k₁ (by rw [hnxt]; dsimp only; omega)
      have hC_split : C.verts.take (idxA + 1) ++ (C.verts.drop (idxA + 1)) = C.verts := List.take_append_drop _ _
      have hnd_split : (C.verts.take (idxA + 1) ++ C.verts.drop (idxA + 1)).Nodup := by
        rw [hC_split]; exact C.nodup
      have hdisj := (List.nodup_append.mp hnd_split).2.2
      refine List.nodup_append.mpr ⟨C.nodup.drop, C.nodup.take, fun x hx y hy hxy => ?_⟩
      subst hxy
      rcases List.mem_iff_getElem.mp hx with ⟨m, hm, hxm⟩
      have hm_lt : idxB + m < C.verts.length := by rw [List.length_drop] at hm; omega
      have hget : x = C.verts[idxB + m]'hm_lt := by rw [← hxm, List.getElem_drop]
      have hx_in_drop : x ∈ C.verts.drop (idxA + 1) := by
        rw [hget]; refine List.mem_iff_getElem.mpr ⟨idxB + m - (idxA + 1), by
          rw [List.length_drop]; omega, by rw [List.getElem_drop]; congr 1; omega⟩
      exact hdisj x hy x hx_in_drop rfl
    · simp only [hlt, ite_false]
      exact (C.nodup.drop).take
  have harc_len2 : 2 ≤ arc.length := by
    dsimp only [arc]
    by_cases hlt : k₀.1 + 1 < r
    · simp only [hlt, ite_true]
      have hnxt : k₁ = ⟨k₀.1 + 1, hlt⟩ := Fin.ext (Nat.mod_eq_of_lt hlt)
      have hidx_lt : idxA < idxB := hπ_ord k₀ k₁ (by rw [hnxt]; dsimp only; omega)
      have hB_lt : idxB < L := (pos (π k₁)).2
      simp only [List.length_append, List.length_drop, List.length_take]
      dsimp only [L] at hB_lt ⊢
      omega
    · simp only [hlt, ite_false]
      have hnxt : k₁ = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp only [k₁, nextIdx]; rw [show k₀.1 + 1 = r by omega, Nat.mod_self])
      have hidx_lt : idxB < idxA := hπ_ord k₁ k₀ (by rw [hnxt]; dsimp only; omega)
      have hA_lt : idxA < L := (pos (π k₀)).2
      simp only [List.length_take, List.length_drop]
      dsimp only [L] at hA_lt ⊢
      omega
  have harc_ne : arc ≠ [] := by
    intro h
    have h0 : arc.length = 0 := congrArg List.length h
    omega
  have harc_fst : firstOpt arc = some (bOf (π k₁)) := by
    have h0 := firstOpt_get0 arc harc_ne
    have hget0 : arc[0]'(by omega) = C.verts[idxB]'(pos (π k₁)).2 := by
      dsimp only [arc]
      by_cases hlt : k₀.1 + 1 < r
      · simp only [hlt, ite_true]
        have hB_lt : idxB < L := (pos (π k₁)).2
        have hdrop_ne : 0 < (C.verts.drop idxB).length := by
          rw [List.length_drop]; dsimp only [L] at hB_lt; omega
        rw [List.getElem_append_left hdrop_ne, List.getElem_drop]; simp
      · simp only [hlt, ite_false]
        rw [List.getElem_take, List.getElem_drop]; simp
    rw [h0, hget0, hpos_eq]
  have harc_lst : lastOpt arc = some (bOf (π k₀)) := by
    have hl := lastOpt_getLast arc harc_ne
    have hgetLast : arc[arc.length - 1]'(by omega) = C.verts[idxA]'(pos (π k₀)).2 := by
      dsimp only [arc]
      by_cases hlt : k₀.1 + 1 < r
      · simp only [hlt, ite_true]
        have hnxt : k₁ = ⟨k₀.1 + 1, hlt⟩ := Fin.ext (Nat.mod_eq_of_lt hlt)
        have hidx_lt : idxA < idxB := hπ_ord k₀ k₁ (by rw [hnxt]; dsimp only; omega)
        have hB_lt : idxB < L := (pos (π k₁)).2
        have hlen_drop : (C.verts.drop idxB).length = L - idxB := List.length_drop
        have hlen_take : (C.verts.take (idxA + 1)).length = idxA + 1 := by
          rw [List.length_take]; exact Nat.min_eq_left (by omega)
        have hle_app : (C.verts.drop idxB).length ≤ ((C.verts.drop idxB ++ C.verts.take (idxA + 1)).length - 1) := by
          rw [List.length_append, hlen_drop, hlen_take]; omega
        rw [List.getElem_append_right hle_app, List.getElem_take]
        congr 1; rw [List.length_append, hlen_drop, hlen_take]; omega
      · simp only [hlt, ite_false]
        have hnxt : k₁ = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp only [k₁, nextIdx]; rw [show k₀.1 + 1 = r by omega, Nat.mod_self])
        have hidx_lt : idxB < idxA := hπ_ord k₁ k₀ (by rw [hnxt]; dsimp only; omega)
        have hA_lt : idxA < L := (pos (π k₀)).2
        have hlen_arc : ((C.verts.drop idxB).take (idxA - idxB + 1)).length = idxA - idxB + 1 := by
          rw [List.length_take, List.length_drop]; exact Nat.min_eq_left (by omega)
        rw [List.getElem_take, List.getElem_drop]
        congr 1; rw [hlen_arc]; omega
    rw [hl, hgetLast, hpos_eq]
  have harc_ch : G.AdjChain arc := by
    have hCc := C.adjChain
    dsimp only [arc]
    by_cases hlt : k₀.1 + 1 < r
    · simp only [hlt, ite_true]
      have hB_lt : idxB < L := (pos (π k₁)).2
      have hd_ne : C.verts.drop idxB ≠ [] := by
        intro h0; have := congrArg List.length h0
        simp only [List.length_drop, List.length_nil] at this
        dsimp only [idxB] at this
        have hB_lt' : (pos (π k₁)).1 < C.verts.length := (pos (π k₁)).2
        omega
      have ht_ne : C.verts.take (idxA + 1) ≠ [] := by
        intro h0; have := congrArg List.length h0
        simp only [List.length_take, List.length_nil] at this
        have hClen := C.len_ge; omega
      apply G.adjChain_append_link _ _ hd_ne ht_ne (G.adjChain_drop idxB C.verts hCc) (G.adjChain_take (idxA + 1) C.verts hCc)
      intro u v hu hv
      have hu' : u = C.verts[L - 1]'(by omega) := by
        have hlg := lastOpt_getLast (C.verts.drop idxB) hd_ne
        have heq := Option.some.inj (hu.symm.trans hlg)
        have hdrop_get : (C.verts.drop idxB)[(C.verts.drop idxB).length - 1]'(by
            cases h : C.verts.drop idxB with | nil => exact False.elim (hd_ne h) | cons _ _ => simp) =
            C.verts[L - 1]'(by omega) := by
          rw [List.getElem_drop]; congr 1; rw [List.length_drop]; omega
        exact heq.trans hdrop_get
      have hv' : v = C.verts[0]'(by omega) := by
        have hfg := firstOpt_get0 (C.verts.take (idxA + 1)) ht_ne
        have heq := Option.some.inj (hv.symm.trans hfg)
        rw [List.getElem_take] at heq; exact heq
      rw [hu', hv']
      have he := C.edges ⟨L - 1, by omega⟩
      have hmod : ((L - 1) + 1) % L = 0 := by rw [show (L - 1) + 1 = L by omega, Nat.mod_self]
      simpa [L, hmod] using he
    · simp only [hlt, ite_false]
      exact G.adjChain_take _ _ (G.adjChain_drop _ _ hCc)
  have harc_covers_Q0 : ∀ q, Q0 q → q ∈ arc := by
    intro q hQq
    rcases List.mem_iff_getElem.mp (hQC q hQq) with ⟨t_idx, ht_lt, hqt⟩
    let t : Fin L := ⟨t_idx, ht_lt⟩
    have hnIn : ¬ InOpenArc k₀ t := fun hIn => hk₀_free t hIn (hqt ▸ hQq)
    dsimp only [InOpenArc] at hnIn
    dsimp only [arc]
    by_cases hlt : k₀.1 + 1 < r
    · simp only [hlt, ite_true] at hnIn ⊢
      change ¬ (idxA < t_idx ∧ t_idx < idxB) at hnIn
      by_cases hle : t_idx ≤ idxA
      · refine List.mem_append_right _ (List.mem_iff_getElem.mpr ⟨t_idx, by
          rw [List.length_take]; omega, by rw [List.getElem_take]; exact hqt⟩)
      · have hge : idxB ≤ t_idx := by omega
        refine List.mem_append_left _ (List.mem_iff_getElem.mpr ⟨t_idx - idxB, by
          rw [List.length_drop]; omega, by rw [List.getElem_drop, ← hqt]; congr 1; omega⟩)
    · simp only [hlt, ite_false] at hnIn ⊢
      change ¬ (idxA < t_idx ∨ t_idx < idxB) at hnIn
      have hbounds : idxB ≤ t_idx ∧ t_idx ≤ idxA := by omega
      have hA_lt : idxA < L := (pos (π k₀)).2
      refine List.mem_iff_getElem.mpr ⟨t_idx - idxB, by
        rw [List.length_take, List.length_drop]; omega, by
        rw [List.getElem_take, List.getElem_drop, ← hqt]; congr 1; omega⟩
  have hpA_spec := hb_spec (π k₀)
  have hpB_spec := hb_spec (π k₁)
  have hpA_len2 : 2 ≤ pA.length := by
    have hbw : bOf (π k₀) ≠ w := fun h => hnwC (h ▸ hpA_spec.2.2.2.2.1)
    cases hp : pA with
    | nil => exact False.elim (hpA_spec.1 hp)
    | cons x xs =>
      cases xs with
      | nil =>
        have hx : x = w := by have := hpA_spec.2.2.1; dsimp only [pA] at hp; rw [hp] at this; exact Option.some.inj this
        have hb : x = bOf (π k₀) := by have := hpA_spec.2.2.2.1; dsimp only [pA] at hp; rw [hp] at this; exact Option.some.inj this
        exact False.elim (hbw (hb.symm.trans hx))
      | cons _ _ => simp
  have hpB_len2 : 2 ≤ pB.length := by
    have hbw : bOf (π k₁) ≠ w := fun h => hnwC (h ▸ hpB_spec.2.2.2.2.1)
    cases hp : pB with
    | nil => exact False.elim (hpB_spec.1 hp)
    | cons x xs =>
      cases xs with
      | nil =>
        have hx : x = w := by have := hpB_spec.2.2.1; dsimp only [pB] at hp; rw [hp] at this; exact Option.some.inj this
        have hb : x = bOf (π k₁) := by have := hpB_spec.2.2.2.1; dsimp only [pB] at hp; rw [hp] at this; exact Option.some.inj this
        exact False.elim (hbw (hb.symm.trans hx))
      | cons _ _ => simp
  let bridgeA := pA.dropLast.reverse
  let bridgeB := pB.dropLast.tail
  let bridge := bridgeA ++ bridgeB
  have hbA_ne : bridgeA ≠ [] := by
    intro h0; have := congrArg List.length h0; simp [bridgeA, List.length_dropLast] at this; omega
  have hbridge_ne : bridge ≠ [] := by
    intro h0; have := List.append_eq_nil_iff.mp h0; exact hbA_ne this.1
  have hbridgeA_not_C : ∀ z ∈ bridgeA, z ∉ C.verts := by
    intro z hz hzC
    have hz_dl : z ∈ pA.dropLast := List.mem_reverse.mp hz
    have hz_in : z ∈ pA := mem_dropLast_subset pA hz_dl
    have hzb := hpA_spec.2.2.2.2.2.2 z hz_in hzC
    exact dropLast_mem_ne_last hpA_spec.2.1 hpA_spec.2.2.2.1 hz_dl hzb
  have hbridgeB_not_C : ∀ z ∈ bridgeB, z ∉ C.verts := by
    intro z hz hzC
    have hz_dl : z ∈ pB.dropLast := List.mem_of_mem_tail hz
    have hz_in : z ∈ pB := mem_dropLast_subset pB hz_dl
    have hzb := hpB_spec.2.2.2.2.2.2 z hz_in hzC
    exact dropLast_mem_ne_last hpB_spec.2.1 hpB_spec.2.2.2.1 hz_dl hzb
  have hbridgeA_nd : bridgeA.Nodup := nodup_reverse' (nodup_dropLast pA hpA_spec.2.1)
  have hbridgeB_nd : bridgeB.Nodup := (nodup_dropLast pB hpB_spec.2.1).tail
  have hbB_in_tail : ∀ z ∈ bridgeB, z ∈ pB.tail := by
    intro z hz
    cases hp : pB with
    | nil => exact False.elim (hpB_spec.1 hp)
    | cons x xs =>
      cases xs with
      | nil => simp [bridgeB, hp] at hz
      | cons y ys =>
        dsimp only [bridgeB] at hz
        rw [hp, List.dropLast_cons_cons, List.tail_cons] at hz
        simpa [hp] using mem_dropLast_subset (y :: ys) hz
  have hbridge_disj_AB : ∀ z, z ∈ bridgeA → z ∉ bridgeB := by
    intro z hzA hzB
    have hz_tailB : z ∈ pB.tail := hbB_in_tail z hzB
    have hzw : z ≠ w := tail_mem_ne_first hpB_spec.2.1 hpB_spec.2.2.1 hz_tailB
    have hz_dlA : z ∈ pA.dropLast := List.mem_reverse.mp hzA
    have hz_pA : z ∈ pA := mem_dropLast_subset pA hz_dlA
    have hz_tailA : z ∈ pA.tail := by
      cases hp : pA with
      | nil => exact False.elim (hpA_spec.1 hp)
      | cons x xs =>
        have hx : x = w := by have := hpA_spec.2.2.1; dsimp only [pA] at hp; rw [hp] at this; exact Option.some.inj this
        subst x
        rw [hp, List.mem_cons] at hz_pA
        exact hz_pA.resolve_left hzw
    exact hP_disj (π k₀) (π k₁) hπ_ne z hz_tailA hz_tailB
  have hbridge_nd : bridge.Nodup :=
    List.nodup_append.mpr ⟨hbridgeA_nd, hbridgeB_nd, fun x hx y hy hxy => hbridge_disj_AB x hx (hxy ▸ hy)⟩
  let verts := arc ++ bridge
  have hverts_len : 3 ≤ verts.length := by
    simp only [verts, List.length_append]
    have h1 : 1 ≤ bridge.length := by
      cases h : bridge with | nil => exact False.elim (hbridge_ne h) | cons _ _ => simp
    omega
  have hverts_nd : verts.Nodup := by
    rw [List.nodup_append]
    refine ⟨harc_nd, hbridge_nd, fun x hx y hy hxy => ?_⟩
    subst hxy
    have hxC := harc_mem_C x hx
    rcases List.mem_append.mp hy with hyA | hyB
    · exact hbridgeA_not_C x hyA hxC
    · exact hbridgeB_not_C x hyB hxC
  have hbA_ch : G.AdjChain bridgeA :=
    G.adjChain_reverse _ (G.adjChain_dropLast pA hpA_spec.2.2.2.2.2.1)
  have hbB_ch : G.AdjChain bridgeB :=
    G.adjChain_tail (G.adjChain_dropLast pB hpB_spec.2.2.2.2.2.1)
  have hbA_last : lastOpt bridgeA = some w :=
    lastOpt_dropLast_reverse hpA_spec.2.2.1 hpA_len2
  have hbA_fst_adj : ∀ u, firstOpt bridgeA = some u → G.adj (bOf (π k₀)) u := by
    intro u hu
    dsimp only [bridgeA] at hu
    rw [dropLast_reverse_eq_tail] at hu
    cases hrev : pA.reverse with
    | nil => exact False.elim (hpA_spec.1 (List.reverse_eq_nil_iff.mp hrev))
    | cons h1 t1 =>
      rw [hrev] at hu
      have hh1 : h1 = bOf (π k₀) := by
        have := hpA_spec.2.2.2.1; rw [← firstOpt_reverse] at this; dsimp only [pA] at hrev; rw [hrev] at this
        exact Option.some.inj this
      subst h1
      cases t1 with
      | nil => simp [List.tail_cons, firstOpt] at hu
      | cons h2 t2 =>
        simp only [List.tail_cons, firstOpt] at hu
        cases hu
        have hrch := G.adjChain_reverse pA hpA_spec.2.2.2.2.2.1
        rw [hrev] at hrch
        exact hrch.1
  have hbridge_ch : G.AdjChain bridge := by
    cases hbB_m : bridgeB with
    | nil => simpa [bridge, hbB_m] using hbA_ch
    | cons z zs =>
      apply G.adjChain_append_link bridgeA bridgeB hbA_ne (by simp [hbB_m]) hbA_ch (hbB_m ▸ hbB_ch)
      intro u v hu hv
      have hu' : u = w := Option.some.inj (hu.symm.trans hbA_last)
      have hv' : v = z := by rw [hbB_m] at hv; exact Option.some.inj hv.symm
      rw [hu', hv']
      cases hp : pB with
      | nil => exact False.elim (hpB_spec.1 hp)
      | cons x xs =>
        have hx : x = w := by have := hpB_spec.2.2.1; dsimp only [pB] at hp; rw [hp] at this; exact Option.some.inj this
        subst x
        cases xs with
        | nil => simp [bridgeB, hp] at hbB_m
        | cons y ys =>
          cases ys with
          | nil => simp [bridgeB, hp] at hbB_m
          | cons y₂ ys' =>
            dsimp only [bridgeB] at hbB_m
            rw [hp, List.dropLast_cons_cons, List.dropLast_cons_cons, List.tail_cons] at hbB_m
            cases hbB_m
            have hc := hpB_spec.2.2.2.2.2.1; dsimp only [pB] at hp; rw [hp] at hc; exact hc.1
  have hverts_ch : G.AdjChain verts := by
    apply G.adjChain_append_link arc bridge harc_ne hbridge_ne harc_ch hbridge_ch
    intro u v hu hv
    have hu' : u = bOf (π k₀) := Option.some.inj (hu.symm.trans harc_lst)
    rw [hu']
    have hv' : firstOpt bridgeA = some v := by
      rw [firstOpt_append_of_ne_nil bridgeA bridgeB hbA_ne] at hv; exact hv
    exact hbA_fst_adj v hv'
  have hwrap : G.adj (verts[verts.length - 1]'(by omega)) (verts[0]'(by omega)) := by
    have hne_v : verts ≠ [] := List.ne_nil_of_length_pos (by omega)
    have h0 := firstOpt_get0 verts hne_v
    have hfst : firstOpt verts = some (bOf (π k₁)) := by
      rw [firstOpt_append_of_ne_nil arc bridge harc_ne]; exact harc_fst
    have h0_eq : verts[0]'(by omega) = bOf (π k₁) := Option.some.inj (h0.symm.trans hfst)
    have hl := lastOpt_getLast verts hne_v
    have hlst_v : lastOpt verts = lastOpt bridge := lastOpt_append_ne_nil arc bridge harc_ne hbridge_ne
    have hlast_adj : ∀ u, lastOpt bridge = some u → G.adj u (bOf (π k₁)) := by
      intro u hu
      cases hbB_m : bridgeB with
      | nil =>
        have hbu : bridge = bridgeA := by simp [bridge, hbB_m]
        rw [hbu] at hu
        have hu' : u = w := Option.some.inj (hu.symm.trans hbA_last)
        rw [hu']
        cases hp : pB with
        | nil => exact False.elim (hpB_spec.1 hp)
        | cons x xs =>
          have hx : x = w := by have := hpB_spec.2.2.1; dsimp only [pB] at hp; rw [hp] at this; exact Option.some.inj this
          subst x
          cases xs with
          | nil => simp [hp] at hpB_len2
          | cons y ys =>
            cases ys with
            | nil =>
              have hy : y = bOf (π k₁) := by
                have := hpB_spec.2.2.2.1; dsimp only [pB] at hp; rw [hp] at this; exact Option.some.inj this
              subst y
              have hc := hpB_spec.2.2.2.2.2.1; dsimp only [pB] at hp; rw [hp] at hc; exact hc.1
            | cons y₂ ys' =>
              dsimp only [bridgeB] at hbB_m
              rw [hp, List.dropLast_cons_cons, List.dropLast_cons_cons, List.tail_cons] at hbB_m
              simp at hbB_m
      | cons _ _ =>
        have hlst_b : lastOpt bridge = lastOpt bridgeB := by
          dsimp only [bridge]; rw [lastOpt_append_ne_nil bridgeA bridgeB hbA_ne (by simp [hbB_m])]
        rw [hlst_b] at hu
        have hp_dl := hpB_spec.2.2.2.2.2.1
        cases hp : pB with
        | nil => exact False.elim (hpB_spec.1 hp)
        | cons x xs =>
          dsimp only [pB] at hp
          rw [hp] at hp_dl
          have hlast_pb : lastOpt xs = some (bOf (π k₁)) := by
            cases xs with
            | nil => dsimp only [pB] at hpB_len2; rw [hp] at hpB_len2; simp at hpB_len2
            | cons _ _ => have := hpB_spec.2.2.2.1; rw [hp] at this; exact this
          cases xs with
          | nil => dsimp only [pB] at hpB_len2; rw [hp] at hpB_len2; simp at hpB_len2
          | cons y ys =>
            have hdl_tail : bridgeB = (y :: ys).dropLast := by
              dsimp only [bridgeB, pB]
              rw [hp]
              cases ys with | nil => rfl | cons _ _ => rfl
            rw [hdl_tail] at hu
            have hadj_dl : ∀ (l : List (Fin N)) (b u : Fin N), 2 ≤ l.length → G.AdjChain l →
                lastOpt l = some b → lastOpt l.dropLast = some u → G.adj u b := by
              intro l b u hl2 hcl hlb hlu
              induction l with
              | nil => simp at hl2
              | cons _ l' ihl =>
                cases l' with
                | nil => simp at hl2
                | cons c cs =>
                  cases cs with
                  | nil =>
                    simp only [lastOpt] at hlb
                    simp only [List.dropLast_cons_cons, List.dropLast_singleton, lastOpt] at hlu
                    cases hlb; cases hlu; exact hcl.1
                  | cons d ds =>
                    rw [List.dropLast_cons_cons, lastOpt_cons_ne_nil _ _ (by simp)] at hlu
                    exact ihl (by simp) hcl.2 hlb hlu
            have hys_len2 : 2 ≤ (y :: ys).length := by
              cases ys with | nil => simp [hdl_tail] at hbB_m | cons _ _ => simp
            exact hadj_dl (y :: ys) (bOf (π k₁)) u hys_len2 hp_dl.2 hlast_pb hu
    rw [h0_eq]
    exact hlast_adj (verts[verts.length - 1]'(by omega)) (hlst_v.symm.trans hl)
  let C' := G.simpleCycleOfChain verts hverts_len hverts_nd hverts_ch hwrap
  refine ⟨C', ?_, ?_, π k₀, π k₁, hπ_ne, ?_, ?_⟩
  · change w ∈ verts
    exact List.mem_append_right arc (List.mem_append_left bridgeB (mem_of_lastOpt_eq hbA_last))
  · intro q hQq
    exact List.mem_append_left bridge (harc_covers_Q0 q hQq)
  · intro b hb
    have hbe : b = bOf (π k₀) := Option.some.inj (hb.symm.trans hpA_spec.2.2.2.1)
    subst b
    exact List.mem_append_left bridge (mem_of_lastOpt_eq harc_lst)
  · intro b hb
    have hbe : b = bOf (π k₁) := Option.some.inj (hb.symm.trans hpB_spec.2.2.2.1)
    subst b
    exact List.mem_append_left bridge (mem_of_firstOpt_eq harc_fst)

/-- **Cycle Fan-Rerouting (`SGraph.fan_reroute_cycle`)**:
Given a simple cycle `C`, a vertex subset `Q0 ⊆ V(C)` of cardinality `s ≥ 1`, an outside
vertex `w ∉ V(C)`, and an `(s + 1)`-fan from `w` to `V(C)` whose paths meet only at `w`
and hit `V(C)` solely at their endpoints, constructs a new simple cycle `C'` containing
all of `Q0 ∪ {w}`. -/
theorem fan_reroute_cycle (G : SGraph N) (C : G.SimpleCycle) (Q0 : Fin N → Prop)
    (hQC : ∀ q, Q0 q → q ∈ C.verts) (s : Nat) (hs1 : 1 ≤ s) (hQcard : cardFin N Q0 = s)
    (w : Fin N) (hnwC : w ∉ C.verts)
    (Ps : Fin (s + 1) → List (Fin N))
    (hP_spec : ∀ i, ∃ b, Ps i ≠ [] ∧ (Ps i).Nodup ∧ firstOpt (Ps i) = some w ∧
      lastOpt (Ps i) = some b ∧ b ∈ C.verts ∧ G.AdjChain (Ps i) ∧
      ∀ z ∈ Ps i, z ∈ C.verts → z = b)
    (hP_disj : ∀ i j, i ≠ j → ∀ z, z ∈ (Ps i).tail → z ∉ (Ps j).tail) :
    ∃ C' : G.SimpleCycle, w ∈ C'.verts ∧ ∀ q, Q0 q → q ∈ C'.verts :=
  let ⟨C', hw, hQ, _⟩ := G.fan_reroute_cycle_full C Q0 hQC s hs1 hQcard w hnwC Ps hP_spec hP_disj
  ⟨C', hw, hQ⟩

end FanAndRerouting
end SGraph
end GorskyKuske
