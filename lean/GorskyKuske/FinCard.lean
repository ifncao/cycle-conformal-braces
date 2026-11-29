/-
Copyright (c) 2026 Open Math Problems Contributors.
Finite cardinality and double-counting toolkit over `Fin n` and `V n := Fin n ⊕ Fin n`,
built purely on Lean 4 core (`Init`) with zero external dependencies.
-/

namespace GorskyKuske

open Classical

/-- Canonical bipartition vertex type for an `(n + n)`-vertex bipartite graph:
`Sum.inl a` is part `A` (`Fin n`), `Sum.inr b` is part `B` (`Fin n`). -/
abbrev V (n : Nat) := Fin n ⊕ Fin n

/-- Canonical duplicate-free enumeration of `V n`. -/
def allV (n : Nat) : List (V n) :=
  (List.finRange n).map Sum.inl ++ (List.finRange n).map Sum.inr

theorem mem_allV {n : Nat} (v : V n) : v ∈ allV n := by
  cases v with
  | inl a =>
    exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange a))
  | inr b =>
    exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange b))

theorem length_allV (n : Nat) : (allV n).length = 2 * n := by
  simp [allV, List.length_append, List.length_map, List.length_finRange]
  omega

theorem list_nodup_map {α β : Type _} (f : α → β) (hf : ∀ a b, f a = f b → a = b)
    {l : List α} (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hl.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨y, hy, hyx⟩
    exact hl.1 ((hf y x hyx) ▸ hy)

theorem nodup_allV (n : Nat) : (allV n).Nodup := by
  have h1 : ((List.finRange n).map (Sum.inl : Fin n → V n)).Nodup :=
    list_nodup_map (Sum.inl : Fin n → V n) (fun _ _ h => Sum.inl.inj h) (List.nodup_finRange n)
  have h2 : ((List.finRange n).map (Sum.inr : Fin n → V n)).Nodup :=
    list_nodup_map (Sum.inr : Fin n → V n) (fun _ _ h => Sum.inr.inj h) (List.nodup_finRange n)
  rw [allV, List.nodup_append]
  refine ⟨h1, h2, ?_⟩
  intro x hx y hy hxy
  rw [List.mem_map] at hx hy
  rcases hx with ⟨a, _, rfl⟩
  rcases hy with ⟨b, _, rfl⟩
  exact Sum.inl_ne_inr hxy

/-- Cardinality of a predicate `P` restricted to elements of a list `l` (noncomputable via `Classical`). -/
noncomputable def listCard {α : Type _} (l : List α) (P : α → Prop) : Nat :=
  match l with
  | [] => 0
  | x :: xs => (if P x then 1 else 0) + listCard xs P

/-- Sum of `f` over elements of a list `l`. -/
noncomputable def listSum {α : Type _} (l : List α) (f : α → Nat) : Nat :=
  match l with
  | [] => 0
  | x :: xs => f x + listSum xs f

/-- Sum of `f` over `Fin r`. -/
def finSum : (r : Nat) → (Fin r → Nat) → Nat
  | 0, _ => 0
  | r + 1, f => f 0 + finSum r (fun i => f i.succ)

/-- Cardinality of a subset `P : Fin n → Prop` in one side of the bipartition. -/
noncomputable def cardFin (n : Nat) (P : Fin n → Prop) : Nat :=
  listCard (List.finRange n) P

/-- Cardinality of a subset `P : V n → Prop` of vertices. -/
noncomputable def cardV (n : Nat) (P : V n → Prop) : Nat :=
  listCard (allV n) P

/-! ### Basic `listCard` lemmas -/

@[simp] theorem listCard_nil {α : Type _} (P : α → Prop) : listCard ([] : List α) P = 0 := rfl

@[simp] theorem listCard_cons {α : Type _} (x : α) (xs : List α) (P : α → Prop) :
    listCard (x :: xs) P = (if P x then 1 else 0) + listCard xs P := rfl

theorem listCard_congr {α : Type _} {l : List α} {P Q : α → Prop}
    (h : ∀ x ∈ l, P x ↔ Q x) : listCard l P = listCard l Q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [listCard_cons]
    have hx := h x (List.mem_cons_self)
    have hxs : listCard xs P = listCard xs Q :=
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    rw [hxs]
    by_cases hp : P x
    · have hq : Q x := hx.mp hp
      simp [hp, hq]
    · have hq : ¬ Q x := fun hqx => hp (hx.mpr hqx)
      simp [hp, hq]

theorem listCard_mono {α : Type _} {l : List α} {P Q : α → Prop}
    (h : ∀ x ∈ l, P x → Q x) : listCard l P ≤ listCard l Q := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [listCard_cons]
    have hx := h x List.mem_cons_self
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    by_cases hp : P x <;> by_cases hq : Q x <;> simp_all <;> omega

theorem listCard_strict_mono {α : Type _} {l : List α} {P Q : α → Prop}
    (hle : ∀ x ∈ l, P x → Q x) (hex : ∃ x ∈ l, ¬ P x ∧ Q x) :
    listCard l P < listCard l Q := by
  induction l with
  | nil =>
    rcases hex with ⟨_, hmem, _⟩
    exact False.elim (List.not_mem_nil hmem)
  | cons x xs ih =>
    rcases hex with ⟨w, hw, hnpw, hqw⟩
    rw [List.mem_cons] at hw
    have hx := hle x List.mem_cons_self
    have hle_xs : ∀ y ∈ xs, P y → Q y := fun y hy => hle y (List.mem_cons_of_mem x hy)
    rcases hw with rfl | hmem_xs
    · have hxs_le : listCard xs P ≤ listCard xs Q := listCard_mono hle_xs
      simp only [listCard_cons, hnpw, hqw, ite_false, ite_true]
      omega
    · have hxs_lt : listCard xs P < listCard xs Q := ih hle_xs ⟨w, hmem_xs, hnpw, hqw⟩
      simp only [listCard_cons]
      by_cases hp : P x
      · simp [hp, hx hp]; omega
      · by_cases hq : Q x <;> simp [hp, hq] <;> omega

theorem listCard_le_length {α : Type _} (l : List α) (P : α → Prop) :
    listCard l P ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [listCard_cons, List.length_cons]
    by_cases hp : P x <;> simp [hp] <;> omega

theorem listCard_false {α : Type _} (l : List α) : listCard l (fun _ => False) = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem listCard_true {α : Type _} (l : List α) : listCard l (fun _ => True) = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]; omega

theorem listCard_append {α : Type _} (l₁ l₂ : List α) (P : α → Prop) :
    listCard (l₁ ++ l₂) P = listCard l₁ P + listCard l₂ P := by
  induction l₁ with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

theorem listCard_map {α β : Type _} (f : α → β) (l : List α) (P : β → Prop) :
    listCard (l.map f) P = listCard l (fun x => P (f x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem listCard_pos_iff {α : Type _} {l : List α} {P : α → Prop} :
    0 < listCard l P ↔ ∃ x ∈ l, P x := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [listCard_cons, List.mem_cons]
    constructor
    · intro h
      by_cases hp : P x
      · exact ⟨x, Or.inl rfl, hp⟩
      · simp only [hp, ite_false, Nat.zero_add] at h
        rcases ih.mp h with ⟨y, hy, hpy⟩
        exact ⟨y, Or.inr hy, hpy⟩
    · rintro ⟨y, rfl | hy, hpy⟩
      · simp only [hpy, ite_true]
        omega
      · have : 0 < listCard xs P := ih.mpr ⟨y, hy, hpy⟩
        omega

theorem listCard_eq_zero_iff {α : Type _} {l : List α} {P : α → Prop} :
    listCard l P = 0 ↔ ∀ x ∈ l, ¬ P x := by
  constructor
  · intro h x hx hp
    have hpos : 0 < listCard l P := listCard_pos_iff.mpr ⟨x, hx, hp⟩
    omega
  · intro h
    by_cases hz : listCard l P = 0
    · exact hz
    · exfalso
      rcases listCard_pos_iff.mp (Nat.pos_of_ne_zero hz) with ⟨x, hx, hp⟩
      exact h x hx hp

theorem listCard_add_compl {α : Type _} (l : List α) (P Q : α → Prop) :
    listCard l (fun x => P x ∧ Q x) + listCard l (fun x => P x ∧ ¬ Q x) = listCard l P := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [listCard_cons]
    by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp, hq] <;> omega

theorem listCard_compl {α : Type _} (l : List α) (P : α → Prop) :
    listCard l P + listCard l (fun x => ¬ P x) = l.length := by
  have h := listCard_add_compl l (fun _ => True) P
  simp only [true_and, listCard_true] at h
  exact h

theorem listCard_union_add_inter {α : Type _} (l : List α) (P Q : α → Prop) :
    listCard l (fun x => P x ∨ Q x) + listCard l (fun x => P x ∧ Q x) =
      listCard l P + listCard l Q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [listCard_cons]
    by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp, hq] <;> omega

theorem listCard_union_disjoint {α : Type _} {l : List α} {P Q : α → Prop}
    (h : ∀ x ∈ l, ¬ (P x ∧ Q x)) :
    listCard l (fun x => P x ∨ Q x) = listCard l P + listCard l Q := by
  have h0 : listCard l (fun x => P x ∧ Q x) = 0 := listCard_eq_zero_iff.mpr h
  have hu := listCard_union_add_inter l P Q
  omega

theorem listCard_sdiff_add {α : Type _} {l : List α} {P Q : α → Prop}
    (h : ∀ x ∈ l, Q x → P x) :
    listCard l (fun x => P x ∧ ¬ Q x) + listCard l Q = listCard l P := by
  have hc := listCard_add_compl l P Q
  have hq : listCard l (fun x => P x ∧ Q x) = listCard l Q :=
    listCard_congr (fun x hx => ⟨fun hx' => hx'.2, fun hqx => ⟨h x hx hqx, hqx⟩⟩)
  omega

theorem listCard_eq_singleton {α : Type _} {l : List α} (hn : l.Nodup) (a : α) (ha : a ∈ l) :
    listCard l (fun x => x = a) = 1 := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil ha)
  | cons x xs ih =>
    rw [List.nodup_cons] at hn
    rcases hn with ⟨hxna, hxs⟩
    rw [List.mem_cons] at ha
    rcases ha with hxa | hmem
    · subst hxa
      have hz : listCard xs (fun y => y = a) = 0 :=
        (listCard_eq_zero_iff (P := fun y => y = a)).mpr (fun y hy heq => hxna (heq ▸ hy))
      simp only [listCard_cons, ite_true, hz]
    · have hne : x ≠ a := fun heq => hxna (heq ▸ hmem)
      simp only [listCard_cons, hne, ite_false, ih hxs hmem]

theorem listCard_le_of_inj {α β : Type _} {l₁ : List α} {l₂ : List β}
    (hn₁ : l₁.Nodup) (f : α → β) (P : α → Prop) (Q : β → Prop)
    (hf_mem : ∀ x ∈ l₁, P x → f x ∈ l₂ ∧ Q (f x))
    (hf_inj : ∀ x ∈ l₁, P x → ∀ y ∈ l₁, P y → f x = f y → x = y) :
    listCard l₁ P ≤ listCard l₂ Q := by
  induction l₁ generalizing Q with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [List.nodup_cons] at hn₁
    rcases hn₁ with ⟨hx_not_xs, hxs⟩
    have hmem_xs : ∀ y ∈ xs, P y → f y ∈ l₂ ∧ Q (f y) :=
      fun y hy => hf_mem y (List.mem_cons_of_mem x hy)
    have hinj_xs : ∀ y ∈ xs, P y → ∀ z ∈ xs, P z → f y = f z → y = z :=
      fun y hy hpy z hz => hf_inj y (List.mem_cons_of_mem x hy) hpy z (List.mem_cons_of_mem x hz)
    by_cases hpx : P x
    · let Q' : β → Prop := fun b => Q b ∧ b ≠ f x
      have ih_res : listCard xs P ≤ listCard l₂ Q' := by
        apply ih hxs Q'
        · intro y hy hpy
          have ⟨hyl, hqy⟩ := hmem_xs y hy hpy
          have hne : f y ≠ f x := by
            intro heq
            have hyx : y = x := hf_inj y (List.mem_cons_of_mem x hy) hpy x List.mem_cons_self hpx heq
            exact hx_not_xs (hyx ▸ hy)
          exact ⟨hyl, hqy, hne⟩
        · exact hinj_xs
      have ⟨hfx_mem, hfx_q⟩ := hf_mem x List.mem_cons_self hpx
      have hlt : listCard l₂ Q' < listCard l₂ Q := by
        apply listCard_strict_mono
        · intro b _ hb; exact hb.1
        · exact ⟨f x, hfx_mem, fun hb => hb.2 rfl, hfx_q⟩
      simp only [listCard_cons, hpx, ite_true]
      omega
    · have ih_res : listCard xs P ≤ listCard l₂ Q := ih hxs Q hmem_xs hinj_xs
      simp only [listCard_cons, hpx, ite_false]
      omega

theorem listCard_mem_nodup_list {α : Type _} {k l : List α} (hk : k.Nodup) {P : α → Prop}
    (hmem : ∀ x ∈ k, x ∈ l ∧ P x) : k.length ≤ listCard l P := by
  have h1 := listCard_true k
  have h2 : listCard k (fun _ => True) ≤ listCard l P :=
    listCard_le_of_inj hk id (fun _ => True) P
      (fun x hx _ => hmem x hx)
      (fun _ _ _ _ _ _ heq => heq)
  omega

theorem listCard_pos_witness_ne {α : Type _} {l : List α} (hn : l.Nodup) {P : α → Prop}
    (h : 2 ≤ listCard l P) (a : α) : ∃ b ∈ l, P b ∧ b ≠ a := by
  exact Classical.byContradiction fun hnone => by
    have hle : ∀ x ∈ l, P x → x = a := by
      intro x hx hpx
      exact Classical.byContradiction fun hne => hnone ⟨x, hx, hpx, hne⟩
    have hcard1 : listCard l P ≤ listCard l (fun x => x = a) := listCard_mono hle
    have hle1 : listCard l (fun x => x = a) ≤ 1 := by
      by_cases ha : a ∈ l
      · rw [listCard_eq_singleton hn a ha]
        exact Nat.le_refl 1
      · have hz : listCard l (fun x => x = a) = 0 :=
          (listCard_eq_zero_iff (P := fun x => x = a)).mpr (fun x hx heq => ha (heq ▸ hx))
        omega
    omega

/-! ### `listSum` and `finSum` lemmas -/

@[simp] theorem listSum_nil {α : Type _} (f : α → Nat) : listSum ([] : List α) f = 0 := rfl

@[simp] theorem listSum_cons {α : Type _} (x : α) (xs : List α) (f : α → Nat) :
    listSum (x :: xs) f = f x + listSum xs f := rfl

theorem listSum_congr {α : Type _} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x = g x) : listSum l f = listSum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem listSum_add {α : Type _} (l : List α) (f g : α → Nat) :
    listSum l (fun x => f x + g x) = listSum l f + listSum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]; omega

theorem listSum_append {α : Type _} (l₁ l₂ : List α) (f : α → Nat) :
    listSum (l₁ ++ l₂) f = listSum l₁ f + listSum l₂ f := by
  induction l₁ with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

theorem listSum_zero {α : Type _} (l : List α) : listSum l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons _ xs ih => simp [listSum_cons, ih]

theorem double_count {α β : Type _} (l₁ : List α) (l₂ : List β) (R : α → β → Prop) :
    listSum l₁ (fun a => listCard l₂ (fun b => R a b)) =
      listSum l₂ (fun b => listCard l₁ (fun a => R a b)) := by
  induction l₁ with
  | nil =>
    simp only [listSum_nil]
    have hcongr : listSum l₂ (fun b => listCard ([] : List α) (fun a => R a b)) =
        listSum l₂ (fun _ => 0) :=
      listSum_congr (fun _ _ => rfl)
    rw [hcongr, listSum_zero]
  | cons a as iha =>
    simp only [listSum_cons, iha]
    have hsum :
        listCard l₂ (fun b => R a b) + listSum l₂ (fun b => listCard as (fun a' => R a' b)) =
          listSum l₂ (fun b => (if R a b then 1 else 0) + listCard as (fun a' => R a' b)) := by
      clear iha
      induction l₂ with
      | nil => rfl
      | cons b bs ihb =>
        simp only [listCard_cons, listSum_cons]
        omega
    exact hsum

@[simp] theorem finSum_zero (f : Fin 0 → Nat) : finSum 0 f = 0 := rfl

@[simp] theorem finSum_succ (r : Nat) (f : Fin (r + 1) → Nat) :
    finSum (r + 1) f = f 0 + finSum r (fun i => f i.succ) := rfl

theorem finSum_congr : {r : Nat} → {f g : Fin r → Nat} →
    (∀ i, f i = g i) → finSum r f = finSum r g
  | 0, _, _, _ => rfl
  | r + 1, f, g, h => by
    simp [h 0, finSum_congr (r := r) (fun i => h i.succ)]

theorem finSum_add : (r : Nat) → (f g : Fin r → Nat) →
    finSum r (fun i => f i + g i) = finSum r f + finSum r g
  | 0, _, _ => rfl
  | r + 1, f, g => by
    simp only [finSum_succ]
    rw [finSum_add r (fun i => f i.succ) (fun i => g i.succ)]
    omega

theorem finSum_mono : {r : Nat} → {f g : Fin r → Nat} →
    (∀ i, f i ≤ g i) → finSum r f ≤ finSum r g
  | 0, _, _, _ => Nat.le_refl 0
  | r + 1, f, g, h => by
    simp only [finSum_succ]
    have h0 := h 0
    have hr := finSum_mono (r := r) (fun i => h i.succ)
    omega

theorem finSum_const : (r c : Nat) → finSum r (fun _ => c) = r * c
  | 0, _ => by simp
  | r + 1, c => by
    simp only [finSum_succ, finSum_const r c, Nat.succ_mul]
    omega

theorem finSum_pigeonhole_ge {r : Nat} {f : Fin r → Nat} {c : Nat}
    (h : ∀ i, c ≤ f i) : r * c ≤ finSum r f := by
  have hm : finSum r (fun _ => c) ≤ finSum r f := finSum_mono h
  simpa [finSum_const] using hm

theorem finSum_pigeonhole_eq_iff : {r : Nat} → {f : Fin r → Nat} → {c : Nat} →
    (∀ i, c ≤ f i) → finSum r f = r * c → ∀ i, f i = c
  | 0, _, _, _, _, i => Fin.elim0 i
  | r + 1, f, c, hge, heq, i => by
    simp only [finSum_succ, Nat.succ_mul] at heq
    have h0 : c ≤ f 0 := hge 0
    have hr : r * c ≤ finSum r (fun j => f j.succ) := finSum_pigeonhole_ge (fun j => hge j.succ)
    have hf0 : f 0 = c := by omega
    have hfr : finSum r (fun j => f j.succ) = r * c := by omega
    refine Fin.cases hf0 ?_ i
    intro j
    exact finSum_pigeonhole_eq_iff (r := r) (fun k => hge k.succ) hfr j

theorem finSum_exists_pos : {r : Nat} → {f : Fin r → Nat} →
    0 < finSum r f → ∃ i : Fin r, 0 < f i
  | 0, _, h => by simp at h
  | r + 1, f, h => by
    simp only [finSum_succ] at h
    by_cases h0 : 0 < f 0
    · exact ⟨0, h0⟩
    · have hr : 0 < finSum r (fun i => f i.succ) := by omega
      rcases finSum_exists_pos hr with ⟨j, hj⟩
      exact ⟨j.succ, hj⟩

theorem finSum_ge_of_elem : {r : Nat} → (f : Fin r → Nat) → (i : Fin r) → f i ≤ finSum r f
  | 0, _, i => Fin.elim0 i
  | r + 1, f, i => by
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      have := finSum_ge_of_elem (fun k => f k.succ) j
      simp; omega

theorem finSum_card_disjoint {α : Type _} (l : List α) (P : α → Prop) :
    (r : Nat) → (D : Fin r → α → Prop) →
    (∀ x ∈ l, ∀ i j : Fin r, D i x → D j x → i = j) →
    finSum r (fun i => listCard l (fun x => P x ∧ D i x)) =
      listCard l (fun x => P x ∧ ∃ i : Fin r, D i x)
  | 0, D, _ => by
    simp only [finSum_zero]
    symm
    apply listCard_eq_zero_iff.mpr
    intro x _ ⟨_, ⟨i, _⟩⟩
    exact Fin.elim0 i
  | r + 1, D, hdisj => by
    simp only [finSum_succ]
    have hdisj' : ∀ x ∈ l, ∀ i j : Fin r, D i.succ x → D j.succ x → i = j := by
      intro x hx i j hi hj
      have hs := hdisj x hx i.succ j.succ hi hj
      exact Fin.ext (by simp [Fin.ext_iff] at hs; omega)
    rw [finSum_card_disjoint l P r (fun i => D i.succ) hdisj']
    have hsplit : ∀ x ∈ l, (P x ∧ ∃ i : Fin (r + 1), D i x) ↔
        (P x ∧ D 0 x) ∨ (P x ∧ ∃ i : Fin r, D i.succ x) := by
      intro x _
      constructor
      · rintro ⟨hp, i, hi⟩
        refine Fin.cases (fun h0 => Or.inl ⟨hp, h0⟩) (fun j hj => Or.inr ⟨hp, j, hj⟩) i hi
      · rintro (⟨hp, h0⟩ | ⟨hp, j, hj⟩)
        · exact ⟨hp, 0, h0⟩
        · exact ⟨hp, j.succ, hj⟩
    rw [listCard_congr hsplit, listCard_union_disjoint]
    intro x hx ⟨⟨_, h0⟩, ⟨_, j, hj⟩⟩
    have heq := hdisj x hx 0 j.succ h0 hj
    exact absurd heq (Fin.succ_ne_zero j).symm

/-! ### `cardFin` and `cardV` API -/

theorem cardFin_congr {n : Nat} {P Q : Fin n → Prop} (h : ∀ x, P x ↔ Q x) :
    cardFin n P = cardFin n Q :=
  listCard_congr (fun x _ => h x)

theorem cardFin_mono {n : Nat} {P Q : Fin n → Prop} (h : ∀ x, P x → Q x) :
    cardFin n P ≤ cardFin n Q :=
  listCard_mono (fun x _ => h x)

theorem cardFin_strict_mono {n : Nat} {P Q : Fin n → Prop}
    (hle : ∀ x, P x → Q x) (hex : ∃ x, ¬ P x ∧ Q x) :
    cardFin n P < cardFin n Q := by
  rcases hex with ⟨x, hnp, hq⟩
  exact listCard_strict_mono (fun y _ => hle y) ⟨x, List.mem_finRange x, hnp, hq⟩

theorem cardFin_le_n {n : Nat} (P : Fin n → Prop) : cardFin n P ≤ n := by
  simpa [cardFin, List.length_finRange] using listCard_le_length (List.finRange n) P

theorem cardFin_false (n : Nat) : cardFin n (fun _ => False) = 0 :=
  listCard_false _

theorem cardFin_true (n : Nat) : cardFin n (fun _ => True) = n := by
  simpa [cardFin, List.length_finRange] using listCard_true (List.finRange n)

theorem cardFin_pos_iff {n : Nat} {P : Fin n → Prop} : 0 < cardFin n P ↔ ∃ x, P x := by
  rw [cardFin, listCard_pos_iff]
  exact ⟨fun ⟨x, _, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨x, List.mem_finRange x, h⟩⟩

theorem cardFin_eq_zero_iff {n : Nat} {P : Fin n → Prop} : cardFin n P = 0 ↔ ∀ x, ¬ P x := by
  rw [cardFin, listCard_eq_zero_iff]
  exact ⟨fun h x => h x (List.mem_finRange x), fun h x _ => h x⟩

theorem cardFin_add_compl {n : Nat} (P Q : Fin n → Prop) :
    cardFin n (fun x => P x ∧ Q x) + cardFin n (fun x => P x ∧ ¬ Q x) = cardFin n P :=
  listCard_add_compl _ _ _

theorem cardFin_compl {n : Nat} (P : Fin n → Prop) :
    cardFin n P + cardFin n (fun x => ¬ P x) = n := by
  simpa [cardFin, List.length_finRange] using listCard_compl (List.finRange n) P

theorem cardFin_sdiff_add {n : Nat} {P Q : Fin n → Prop} (h : ∀ x, Q x → P x) :
    cardFin n (fun x => P x ∧ ¬ Q x) + cardFin n Q = cardFin n P :=
  listCard_sdiff_add (fun x _ => h x)

theorem cardFin_union_add_inter {n : Nat} (P Q : Fin n → Prop) :
    cardFin n (fun x => P x ∨ Q x) + cardFin n (fun x => P x ∧ Q x) = cardFin n P + cardFin n Q :=
  listCard_union_add_inter _ _ _

theorem cardFin_union_disjoint {n : Nat} {P Q : Fin n → Prop} (h : ∀ x, ¬ (P x ∧ Q x)) :
    cardFin n (fun x => P x ∨ Q x) = cardFin n P + cardFin n Q :=
  listCard_union_disjoint (fun x _ => h x)

theorem cardFin_singleton {n : Nat} (a : Fin n) : cardFin n (fun x => x = a) = 1 :=
  listCard_eq_singleton (List.nodup_finRange n) a (List.mem_finRange a)

theorem cardFin_le_of_inj {n m : Nat} (f : Fin n → Fin m) (P : Fin n → Prop) (Q : Fin m → Prop)
    (hf_mem : ∀ x, P x → Q (f x))
    (hf_inj : ∀ x, P x → ∀ y, P y → f x = f y → x = y) :
    cardFin n P ≤ cardFin m Q :=
  listCard_le_of_inj (List.nodup_finRange n) f P Q
    (fun x _ h => ⟨List.mem_finRange (f x), hf_mem x h⟩)
    (fun x _ hpx y _ hpy heq => hf_inj x hpx y hpy heq)

theorem cardFin_eq_of_bij {n m : Nat} (f : Fin n → Fin m) (P : Fin n → Prop) (Q : Fin m → Prop)
    (hf_mem : ∀ x, P x → Q (f x))
    (hf_inj : ∀ x, P x → ∀ y, P y → f x = f y → x = y)
    (hf_surj : ∀ y, Q y → ∃ x, P x ∧ f x = y) :
    cardFin n P = cardFin m Q := by
  apply Nat.le_antisymm
  · exact cardFin_le_of_inj f P Q hf_mem hf_inj
  · by_cases hq_nonempty : ∃ y, Q y
    · rcases hq_nonempty with ⟨y₀, hy₀⟩
      rcases hf_surj y₀ hy₀ with ⟨x₀, _⟩
      let g : Fin m → Fin n := fun y =>
        if h : Q y then Classical.choose (hf_surj y h) else x₀
      apply cardFin_le_of_inj g Q P
      · intro y hy
        have hgy : g y = Classical.choose (hf_surj y hy) := by simp [g, hy]
        rw [hgy]
        exact (Classical.choose_spec (hf_surj y hy)).1
      · intro y₁ hy₁ y₂ hy₂ heq
        have hspec₁ := Classical.choose_spec (hf_surj y₁ hy₁)
        have hspec₂ := Classical.choose_spec (hf_surj y₂ hy₂)
        have hg₁ : g y₁ = Classical.choose (hf_surj y₁ hy₁) := by simp [g, hy₁]
        have hg₂ : g y₂ = Classical.choose (hf_surj y₂ hy₂) := by simp [g, hy₂]
        rw [← hspec₁.2, ← hspec₂.2, ← hg₁, ← hg₂, heq]
    · have h0 : cardFin m Q = 0 := cardFin_eq_zero_iff.mpr (fun y hy => hq_nonempty ⟨y, hy⟩)
      omega

theorem listCard_double_count_sum_eq {n : Nat} {r : Nat} (D : Fin r → V n → Prop)
    (hdisj : ∀ x, ∀ i j : Fin r, D i x → D j x → i = j) (P : V n → Prop) :
    finSum r (fun i => cardV n (fun x => P x ∧ D i x)) =
      cardV n (fun x => P x ∧ ∃ i : Fin r, D i x) :=
  finSum_card_disjoint (allV n) P r D (fun x _ => hdisj x)

theorem cardV_pos_witness_ne {n : Nat} {P : V n → Prop}
    (h : 2 ≤ cardV n P) (a : V n) : ∃ b, P b ∧ b ≠ a := by
  rcases listCard_pos_witness_ne (nodup_allV n) h a with ⟨b, _, hpb, hne⟩
  exact ⟨b, hpb, hne⟩

theorem cardFin_pos_witness_ne {n : Nat} {P : Fin n → Prop}
    (h : 2 ≤ cardFin n P) (a : Fin n) : ∃ b, P b ∧ b ≠ a := by
  rcases listCard_pos_witness_ne (List.nodup_finRange n) h a with ⟨b, _, hpb, hne⟩
  exact ⟨b, hpb, hne⟩

/-! ### `cardV` API -/

theorem cardV_congr {n : Nat} {P Q : V n → Prop} (h : ∀ x, P x ↔ Q x) :
    cardV n P = cardV n Q :=
  listCard_congr (fun x _ => h x)

theorem cardV_mono {n : Nat} {P Q : V n → Prop} (h : ∀ x, P x → Q x) :
    cardV n P ≤ cardV n Q :=
  listCard_mono (fun x _ => h x)

theorem cardV_strict_mono {n : Nat} {P Q : V n → Prop}
    (hle : ∀ x, P x → Q x) (hex : ∃ x, ¬ P x ∧ Q x) :
    cardV n P < cardV n Q := by
  rcases hex with ⟨x, hnp, hq⟩
  exact listCard_strict_mono (fun y _ => hle y) ⟨x, mem_allV x, hnp, hq⟩

theorem cardV_eq_add {n : Nat} (P : V n → Prop) :
    cardV n P = cardFin n (fun a => P (.inl a)) + cardFin n (fun b => P (.inr b)) := by
  simp only [cardV, allV, listCard_append, listCard_map, cardFin]

theorem cardV_le_two_mul {n : Nat} (P : V n → Prop) : cardV n P ≤ 2 * n := by
  simpa [cardV, length_allV] using listCard_le_length (allV n) P

theorem cardV_false (n : Nat) : cardV n (fun _ => False) = 0 :=
  listCard_false _

theorem cardV_true (n : Nat) : cardV n (fun _ => True) = 2 * n := by
  simpa [cardV, length_allV] using listCard_true (allV n)

theorem cardV_pos_iff {n : Nat} {P : V n → Prop} : 0 < cardV n P ↔ ∃ x, P x := by
  rw [cardV, listCard_pos_iff]
  exact ⟨fun ⟨x, _, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨x, mem_allV x, h⟩⟩

theorem cardV_eq_zero_iff {n : Nat} {P : V n → Prop} : cardV n P = 0 ↔ ∀ x, ¬ P x := by
  rw [cardV, listCard_eq_zero_iff]
  exact ⟨fun h x => h x (mem_allV x), fun h x _ => h x⟩

theorem cardV_add_compl {n : Nat} (P Q : V n → Prop) :
    cardV n (fun x => P x ∧ Q x) + cardV n (fun x => P x ∧ ¬ Q x) = cardV n P :=
  listCard_add_compl _ _ _

theorem cardV_compl {n : Nat} (P : V n → Prop) :
    cardV n P + cardV n (fun x => ¬ P x) = 2 * n := by
  simpa [cardV, length_allV] using listCard_compl (allV n) P

theorem cardV_sdiff_add {n : Nat} {P Q : V n → Prop} (h : ∀ x, Q x → P x) :
    cardV n (fun x => P x ∧ ¬ Q x) + cardV n Q = cardV n P :=
  listCard_sdiff_add (fun x _ => h x)

theorem cardV_union_add_inter {n : Nat} (P Q : V n → Prop) :
    cardV n (fun x => P x ∨ Q x) + cardV n (fun x => P x ∧ Q x) = cardV n P + cardV n Q :=
  listCard_union_add_inter _ _ _

theorem cardV_union_disjoint {n : Nat} {P Q : V n → Prop} (h : ∀ x, ¬ (P x ∧ Q x)) :
    cardV n (fun x => P x ∨ Q x) = cardV n P + cardV n Q :=
  listCard_union_disjoint (fun x _ => h x)

theorem cardV_singleton {n : Nat} (a : V n) : cardV n (fun x => x = a) = 1 :=
  listCard_eq_singleton (nodup_allV n) a (mem_allV a)

theorem cardV_le_of_inj {n m : Nat} (f : V n → V m) (P : V n → Prop) (Q : V m → Prop)
    (hf_mem : ∀ x, P x → Q (f x))
    (hf_inj : ∀ x, P x → ∀ y, P y → f x = f y → x = y) :
    cardV n P ≤ cardV m Q :=
  listCard_le_of_inj (nodup_allV n) f P Q
    (fun x _ h => ⟨mem_allV (f x), hf_mem x h⟩)
    (fun x _ hpx y _ hpy heq => hf_inj x hpx y hpy heq)

end GorskyKuske
