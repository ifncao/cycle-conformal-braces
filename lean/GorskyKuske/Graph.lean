/-
Copyright (c) 2026 Open Math Problems Contributors.
Finite simple bipartite graphs on `V n := Fin n ⊕ Fin n`, edge double-counting,
simple paths, connected components, vertex cuts, connectivity, and deletion lemmas.
-/
import GorskyKuske.FinCard

namespace GorskyKuske

open Classical

/-- Simple bipartite graph on `n + n` vertices `Fin n ⊕ Fin n` (`inl` = part `A`, `inr` = part `B`). -/
structure BipGraph (n : Nat) where
  adjAB : Fin n → Fin n → Prop

namespace BipGraph

section Basic
variable {n : Nat} (G : BipGraph n)

/-- Symmetric adjacency relation on `V n`. -/
def adj : V n → V n → Prop
  | .inl a, .inr b => G.adjAB a b
  | .inr b, .inl a => G.adjAB a b
  | _, _ => False

@[simp] theorem adj_inl_inr (a b : Fin n) : G.adj (.inl a) (.inr b) ↔ G.adjAB a b := Iff.rfl
@[simp] theorem adj_inr_inl (b a : Fin n) : G.adj (.inr b) (.inl a) ↔ G.adjAB a b := Iff.rfl
@[simp] theorem adj_inl_inl (a₁ a₂ : Fin n) : ¬ G.adj (.inl a₁) (.inl a₂) := fun h => h
@[simp] theorem adj_inr_inr (b₁ b₂ : Fin n) : ¬ G.adj (.inr b₁) (.inr b₂) := fun h => h

theorem adj_symm {u v : V n} (h : G.adj u v) : G.adj v u := by
  cases u <;> cases v <;> exact h

theorem adj_irrefl (u : V n) : ¬ G.adj u u := by
  cases u <;> simp [adj]

theorem adj_other_side {u v : V n} (h : G.adj u v) :
    (∃ a b, u = .inl a ∧ v = .inr b) ∨ (∃ b a, u = .inr b ∧ v = .inl a) := by
  cases u with
  | inl a =>
    cases v with
    | inl _ => exact False.elim h
    | inr b => exact Or.inl ⟨a, b, rfl, rfl⟩
  | inr b =>
    cases v with
    | inl a => exact Or.inr ⟨b, a, rfl, rfl⟩
    | inr _ => exact False.elim h

/-- Degree of `a ∈ A` and `b ∈ B`. -/
noncomputable def degA (a : Fin n) : Nat := cardFin n (fun b => G.adjAB a b)
noncomputable def degB (b : Fin n) : Nat := cardFin n (fun a => G.adjAB a b)
noncomputable def deg (v : V n) : Nat := cardV n (fun w => G.adj v w)

theorem deg_inl (a : Fin n) : G.deg (.inl a) = G.degA a := by
  rw [deg, cardV_eq_add]
  have hz : cardFin n (fun a' => G.adj (.inl a) (.inl a')) = 0 :=
    cardFin_eq_zero_iff.mpr (fun a' h => h)
  rw [hz, Nat.zero_add]
  rfl

theorem deg_inr (b : Fin n) : G.deg (.inr b) = G.degB b := by
  rw [deg, cardV_eq_add]
  have hz : cardFin n (fun b' => G.adj (.inr b) (.inr b')) = 0 :=
    cardFin_eq_zero_iff.mpr (fun b' h => h)
  rw [hz, Nat.add_zero]
  rfl

theorem degA_le_n (a : Fin n) : G.degA a ≤ n := cardFin_le_n _
theorem degB_le_n (b : Fin n) : G.degB b ≤ n := cardFin_le_n _
theorem deg_le_n (v : V n) : G.deg v ≤ n := by
  cases v with
  | inl a => simpa [deg_inl] using G.degA_le_n a
  | inr b => simpa [deg_inr] using G.degB_le_n b

def IsRegular (ℓ : Nat) : Prop := ∀ v : V n, G.deg v = ℓ
def MinDegAtLeast (d : Nat) : Prop := ∀ v : V n, d ≤ G.deg v
def IsCompleteBipartite : Prop := ∀ a b : Fin n, G.adjAB a b

theorem isRegular_minDeg {ℓ : Nat} (h : G.IsRegular ℓ) : G.MinDegAtLeast ℓ :=
  fun v => Nat.le_of_eq (h v).symm

theorem isCompleteBipartite_of_deg_eq {ℓ : Nat} (hn : n = ℓ) (hreg : G.IsRegular ℓ) :
    G.IsCompleteBipartite := by
  intro a b
  exact Classical.byContradiction fun hnab => by
    have hlt : G.degA a < n := by
      have h1 : G.degA a < cardFin n (fun _ => True) := by
        rw [degA]
        exact cardFin_strict_mono (fun _ _ => trivial) ⟨b, hnab, trivial⟩
      rw [cardFin_true] at h1
      exact h1
    have hda : G.degA a = ℓ := by simpa [deg_inl] using hreg (.inl a)
    omega

theorem not_complete_of_deg_lt {ℓ : Nat} (hreg : G.IsRegular ℓ) (hlt : ℓ < n) :
    ¬ G.IsCompleteBipartite := by
  intro hK
  by_cases hn : 0 < n
  · have ha : Fin n := ⟨0, hn⟩
    have hda : G.degA ha = n := by
      calc G.degA ha
        _ = cardFin n (fun b => G.adjAB ha b) := rfl
        _ = cardFin n (fun _ => True) := cardFin_congr (fun b => ⟨fun _ => trivial, fun _ => hK ha b⟩)
        _ = n := cardFin_true n
    have hda' : G.degA ha = ℓ := by simpa [deg_inl] using hreg (.inl ha)
    omega
  · omega

theorem exists_n_ge_deg_plus_one {ℓ : Nat} (hreg : G.IsRegular ℓ) (hnotK : ¬ G.IsCompleteBipartite) :
    ℓ + 1 ≤ n := by
  have hle : ℓ ≤ n := by
    by_cases hn : 0 < n
    · have ha : Fin n := ⟨0, hn⟩
      have h1 := G.deg_le_n (.inl ha)
      rw [hreg (.inl ha)] at h1
      exact h1
    · have h0 : n = 0 := by omega
      subst h0
      exfalso
      exact hnotK (fun a => Fin.elim0 a)
  by_cases heq : n = ℓ
  · exact absurd (G.isCompleteBipartite_of_deg_eq heq hreg) hnotK
  · omega

/-! ### Bipartite Edge Double Counting -/

/-- Number of edges between `PA ⊆ A` and `PB ⊆ B`. -/
noncomputable def edgeCountAB (PA PB : Fin n → Prop) : Nat :=
  listSum (List.finRange n) (fun a => cardFin n (fun b => PA a ∧ PB b ∧ G.adjAB a b))

theorem edgeCountAB_symm (PA PB : Fin n → Prop) :
    G.edgeCountAB PA PB =
      listSum (List.finRange n) (fun b => cardFin n (fun a => PA a ∧ PB b ∧ G.adjAB a b)) := by
  simpa [edgeCountAB, cardFin] using
    double_count (List.finRange n) (List.finRange n) (fun a b => PA a ∧ PB b ∧ G.adjAB a b)

theorem edgeCountAB_congr {PA₁ PA₂ PB₁ PB₂ : Fin n → Prop}
    (hA : ∀ a, PA₁ a ↔ PA₂ a) (hB : ∀ b, PB₁ b ↔ PB₂ b) :
    G.edgeCountAB PA₁ PB₁ = G.edgeCountAB PA₂ PB₂ := by
  apply listSum_congr
  intro a _
  exact cardFin_congr (fun b => by simp only [hA a, hB b])

theorem edgeCountAB_mono {PA₁ PA₂ PB₁ PB₂ : Fin n → Prop}
    (hA : ∀ a, PA₁ a → PA₂ a) (hB : ∀ b, PB₁ b → PB₂ b) :
    G.edgeCountAB PA₁ PB₁ ≤ G.edgeCountAB PA₂ PB₂ := by
  have hsum : ∀ l : List (Fin n),
      listSum l (fun a => cardFin n (fun b => PA₁ a ∧ PB₁ b ∧ G.adjAB a b)) ≤
      listSum l (fun a => cardFin n (fun b => PA₂ a ∧ PB₂ b ∧ G.adjAB a b)) := by
    intro l
    induction l with
    | nil => exact Nat.le_refl 0
    | cons x xs ih =>
      simp only [listSum_cons]
      have hcard : cardFin n (fun b => PA₁ x ∧ PB₁ b ∧ G.adjAB x b) ≤
          cardFin n (fun b => PA₂ x ∧ PB₂ b ∧ G.adjAB x b) :=
        cardFin_mono (fun b ⟨ha, hb, hadj⟩ => ⟨hA x ha, hB b hb, hadj⟩)
      omega
  exact hsum (List.finRange n)

theorem edgeCountAB_false_right (PA : Fin n → Prop) : G.edgeCountAB PA (fun _ => False) = 0 := by
  have hz : ∀ l : List (Fin n),
      listSum l (fun a => cardFin n (fun b => PA a ∧ False ∧ G.adjAB a b)) = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [listSum_cons]
      have h0 : cardFin n (fun b => PA a ∧ False ∧ G.adjAB a b) = 0 :=
        cardFin_eq_zero_iff.mpr (fun b h => h.2.1)
      omega
  exact hz (List.finRange n)

theorem edgeCountAB_add_right (PA PB₁ PB₂ : Fin n → Prop) (hdisj : ∀ b, ¬ (PB₁ b ∧ PB₂ b)) :
    G.edgeCountAB PA (fun b => PB₁ b ∨ PB₂ b) = G.edgeCountAB PA PB₁ + G.edgeCountAB PA PB₂ := by
  unfold edgeCountAB
  rw [← listSum_add]
  apply listSum_congr
  intro a _
  rw [← cardFin_union_disjoint (fun b ⟨h1, h2⟩ => hdisj b ⟨h1.2.1, h2.2.1⟩)]
  exact cardFin_congr (fun b => by
    constructor
    · rintro ⟨ha, hb1 | hb2, hadj⟩
      · exact Or.inl ⟨ha, hb1, hadj⟩
      · exact Or.inr ⟨ha, hb2, hadj⟩
    · rintro (⟨ha, hb1, hadj⟩ | ⟨ha, hb2, hadj⟩)
      · exact ⟨ha, Or.inl hb1, hadj⟩
      · exact ⟨ha, Or.inr hb2, hadj⟩)

theorem edgeCountAB_add_left (PA₁ PA₂ PB : Fin n → Prop) (hdisj : ∀ a, ¬ (PA₁ a ∧ PA₂ a)) :
    G.edgeCountAB (fun a => PA₁ a ∨ PA₂ a) PB = G.edgeCountAB PA₁ PB + G.edgeCountAB PA₂ PB := by
  rw [edgeCountAB_symm, edgeCountAB_symm G PA₁ PB, edgeCountAB_symm G PA₂ PB, ← listSum_add]
  apply listSum_congr
  intro b _
  rw [← cardFin_union_disjoint (fun a ⟨h1, h2⟩ => hdisj a ⟨h1.1, h2.1⟩)]
  exact cardFin_congr (fun a => by
    constructor
    · rintro ⟨ha1 | ha2, hb, hadj⟩
      · exact Or.inl ⟨ha1, hb, hadj⟩
      · exact Or.inr ⟨ha2, hb, hadj⟩
    · rintro (⟨ha1, hb, hadj⟩ | ⟨ha2, hb, hadj⟩)
      · exact ⟨Or.inl ha1, hb, hadj⟩
      · exact ⟨Or.inr ha2, hb, hadj⟩)

theorem edgeCountAB_split_right (PA PB Q : Fin n → Prop) :
    G.edgeCountAB PA (fun b => PB b ∧ Q b) + G.edgeCountAB PA (fun b => PB b ∧ ¬ Q b) =
      G.edgeCountAB PA PB := by
  rw [← G.edgeCountAB_add_right PA (fun b => PB b ∧ Q b) (fun b => PB b ∧ ¬ Q b)
    (fun b ⟨h1, h2⟩ => h2.2 h1.2)]
  exact G.edgeCountAB_congr (fun _ => Iff.rfl) (fun b => by
    constructor
    · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
    · intro hb
      by_cases hq : Q b
      · exact Or.inl ⟨hb, hq⟩
      · exact Or.inr ⟨hb, hq⟩)

theorem edgeCountAB_split_left (PA Q PB : Fin n → Prop) :
    G.edgeCountAB (fun a => PA a ∧ Q a) PB + G.edgeCountAB (fun a => PA a ∧ ¬ Q a) PB =
      G.edgeCountAB PA PB := by
  rw [← G.edgeCountAB_add_left (fun a => PA a ∧ Q a) (fun a => PA a ∧ ¬ Q a) PB
    (fun a ⟨h1, h2⟩ => h2.2 h1.2)]
  exact G.edgeCountAB_congr (fun a => by
    constructor
    · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
    · intro ha
      by_cases hq : Q a
      · exact Or.inl ⟨ha, hq⟩
      · exact Or.inr ⟨ha, hq⟩) (fun _ => Iff.rfl)

theorem edgeCountAB_left_all {ℓ : Nat} (PA : Fin n → Prop)
    (hdeg : ∀ a, PA a → G.degA a = ℓ) :
    G.edgeCountAB PA (fun _ => True) = cardFin n PA * ℓ := by
  have hsum : ∀ l : List (Fin n),
      listSum l (fun a => cardFin n (fun b => PA a ∧ True ∧ G.adjAB a b)) =
        listCard l PA * ℓ := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [listSum_cons, listCard_cons]
      by_cases ha : PA a
      · have hcard : cardFin n (fun b => PA a ∧ True ∧ G.adjAB a b) = G.degA a :=
          cardFin_congr (fun b => by simp [ha])
        rw [hcard, hdeg a ha, ih]
        simp [ha, Nat.add_mul]
      · have hcard : cardFin n (fun b => PA a ∧ True ∧ G.adjAB a b) = 0 :=
          cardFin_eq_zero_iff.mpr (fun b h => ha h.1)
        rw [hcard, ih]
        simp [ha]
  exact hsum (List.finRange n)

theorem edgeCountAB_right_all {ℓ : Nat} (PB : Fin n → Prop)
    (hdeg : ∀ b, PB b → G.degB b = ℓ) :
    G.edgeCountAB (fun _ => True) PB = cardFin n PB * ℓ := by
  rw [edgeCountAB_symm]
  have hsum : ∀ l : List (Fin n),
      listSum l (fun b => cardFin n (fun a => True ∧ PB b ∧ G.adjAB a b)) =
        listCard l PB * ℓ := by
    intro l
    induction l with
    | nil => simp
    | cons b bs ih =>
      simp only [listSum_cons, listCard_cons]
      by_cases hb : PB b
      · have hcard : cardFin n (fun a => True ∧ PB b ∧ G.adjAB a b) = G.degB b :=
          cardFin_congr (fun a => by simp [hb])
        rw [hcard, hdeg b hb, ih]
        simp [hb, Nat.add_mul]
      · have hcard : cardFin n (fun a => True ∧ PB b ∧ G.adjAB a b) = 0 :=
          cardFin_eq_zero_iff.mpr (fun a h => hb h.2.1)
        rw [hcard, ih]
        simp [hb]
  exact hsum (List.finRange n)

theorem edgeCountAB_pos_iff (PA PB : Fin n → Prop) :
    0 < G.edgeCountAB PA PB ↔ ∃ a b, PA a ∧ PB b ∧ G.adjAB a b := by
  constructor
  · intro h
    have hex : ∃ a ∈ List.finRange n, 0 < cardFin n (fun b => PA a ∧ PB b ∧ G.adjAB a b) := by
      have hzero : ¬ ∀ a ∈ List.finRange n, cardFin n (fun b => PA a ∧ PB b ∧ G.adjAB a b) = 0 := by
        intro hall
        have hs : G.edgeCountAB PA PB = 0 := by
          have : ∀ l : List (Fin n),
              (∀ a ∈ l, cardFin n (fun b => PA a ∧ PB b ∧ G.adjAB a b) = 0) →
              listSum l (fun a => cardFin n (fun b => PA a ∧ PB b ∧ G.adjAB a b)) = 0 := by
            intro l hl
            induction l with
            | nil => rfl
            | cons x xs ih =>
              simp [listSum_cons, hl x List.mem_cons_self, ih (fun y hy => hl y (List.mem_cons_of_mem x hy))]
          exact this (List.finRange n) hall
        omega
      exact Classical.byContradiction fun hnone => hzero (fun a ha =>
        Nat.eq_zero_of_not_pos (fun hpos => hnone ⟨a, ha, hpos⟩))
    rcases hex with ⟨a, _, hpos⟩
    rcases cardFin_pos_iff.mp hpos with ⟨b, ha, hb, hadj⟩
    exact ⟨a, b, ha, hb, hadj⟩
  · rintro ⟨a, b, ha, hb, hadj⟩
    have hpos : 0 < cardFin n (fun b' => PA a ∧ PB b' ∧ G.adjAB a b') :=
      cardFin_pos_iff.mpr ⟨b, ha, hb, hadj⟩
    have hmem : a ∈ List.finRange n := List.mem_finRange a
    have hle : cardFin n (fun b' => PA a ∧ PB b' ∧ G.adjAB a b') ≤ G.edgeCountAB PA PB := by
      have hsub : ∀ (l : List (Fin n)) (x : Fin n) (f : Fin n → Nat), x ∈ l → f x ≤ listSum l f := by
        intro l x f hx
        induction l with
        | nil => exact False.elim (List.not_mem_nil hx)
        | cons y ys ih =>
          rw [List.mem_cons] at hx
          rcases hx with rfl | hys
          · simp [listSum_cons]
          · have := ih hys; simp [listSum_cons]; omega
      exact hsub (List.finRange n) a (fun a' => cardFin n (fun b' => PA a' ∧ PB b' ∧ G.adjAB a' b')) hmem
    omega

theorem edgeCountAB_eq_zero_iff (PA PB : Fin n → Prop) :
    G.edgeCountAB PA PB = 0 ↔ ∀ a b, PA a → PB b → ¬ G.adjAB a b := by
  constructor
  · intro h a b ha hb hadj
    have hpos := (G.edgeCountAB_pos_iff PA PB).mpr ⟨a, b, ha, hb, hadj⟩
    omega
  · intro h
    exact Nat.eq_zero_of_not_pos fun hpos => by
      rcases (G.edgeCountAB_pos_iff PA PB).mp hpos with ⟨a, b, ha, hb, hadj⟩
      exact h a b ha hb hadj

theorem edgeCountAB_singleton_left (a₀ : Fin n) (PB : Fin n → Prop) :
    G.edgeCountAB (fun a => a = a₀) PB = cardFin n (fun b => PB b ∧ G.adjAB a₀ b) := by
  have hzero_list : ∀ (l : List (Fin n)), a₀ ∉ l →
      listSum l (fun a => cardFin n (fun b => a = a₀ ∧ PB b ∧ G.adjAB a b)) = 0 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons x xs ih =>
      have hne : x ≠ a₀ := fun h => hl (h ▸ List.mem_cons_self)
      have h0 : cardFin n (fun b => x = a₀ ∧ PB b ∧ G.adjAB x b) = 0 :=
        cardFin_eq_zero_iff.mpr (fun b h => hne h.1)
      have hxs : a₀ ∉ xs := fun h => hl (List.mem_cons_of_mem x h)
      simp only [listSum_cons, h0, ih hxs]
  have hmem_list : ∀ (l : List (Fin n)), l.Nodup → a₀ ∈ l →
      listSum l (fun a => cardFin n (fun b => a = a₀ ∧ PB b ∧ G.adjAB a b)) =
        cardFin n (fun b => PB b ∧ G.adjAB a₀ b) := by
    intro l hl ha
    induction l with
    | nil => exact False.elim (List.not_mem_nil ha)
    | cons x xs ih =>
      rw [List.nodup_cons] at hl
      rw [List.mem_cons] at ha
      rcases ha with ha₀x | hxs
      · subst ha₀x
        have hz := hzero_list xs hl.1
        have hcongr : cardFin n (fun b => a₀ = a₀ ∧ PB b ∧ G.adjAB a₀ b) =
            cardFin n (fun b => PB b ∧ G.adjAB a₀ b) :=
          cardFin_congr (fun b => by simp)
        rw [listSum_cons, hcongr, hz, Nat.add_zero]
      · have hne : x ≠ a₀ := fun h => hl.1 (h ▸ hxs)
        have h0 : cardFin n (fun b => x = a₀ ∧ PB b ∧ G.adjAB x b) = 0 :=
          cardFin_eq_zero_iff.mpr (fun b h => hne h.1)
        simp only [listSum_cons, h0, Nat.zero_add, ih hl.2 hxs]
  exact hmem_list (List.finRange n) (List.nodup_finRange n) (List.mem_finRange a₀)

theorem edgeCountAB_finSum_right {r : Nat} (PA : Fin n → Prop) (D : Fin r → Fin n → Prop)
    (hdisj : ∀ b, ∀ i j : Fin r, D i b → D j b → i = j) :
    finSum r (fun i => G.edgeCountAB PA (D i)) = G.edgeCountAB PA (fun b => ∃ i, D i b) := by
  induction r with
  | zero =>
    simp only [finSum_zero]
    symm
    exact G.edgeCountAB_congr (fun _ => Iff.rfl) (fun _ => ⟨fun ⟨i, _⟩ => Fin.elim0 i, False.elim⟩) |>.trans
      (G.edgeCountAB_false_right PA)
  | succ r ih =>
    simp only [finSum_succ]
    have hdisj' : ∀ b, ∀ i j : Fin r, D i.succ b → D j.succ b → i = j := by
      intro b i j hi hj
      have hs := hdisj b i.succ j.succ hi hj
      exact Fin.ext (by simp [Fin.ext_iff] at hs; omega)
    rw [ih (fun i => D i.succ) hdisj']
    rw [← G.edgeCountAB_add_right PA (D 0) (fun b => ∃ i : Fin r, D i.succ b)]
    · apply G.edgeCountAB_congr (fun _ => Iff.rfl)
      intro b
      constructor
      · rintro (h0 | ⟨i, hi⟩)
        · exact ⟨0, h0⟩
        · exact ⟨i.succ, hi⟩
      · rintro ⟨i, hi⟩
        exact Fin.cases (fun h0 => Or.inl h0) (fun j hj => Or.inr ⟨j, hj⟩) i hi
    · intro b ⟨h0, j, hj⟩
      have heq := hdisj b 0 j.succ h0 hj
      exact absurd heq (Fin.succ_ne_zero j).symm

/-! ### Reachability, Walks, and Simple Paths -/

/-- Reachability between vertices of `U` using only edges inside `U`. -/
inductive ReachIn (U : V n → Prop) : V n → V n → Prop
  | refl {x} (hx : U x) : ReachIn U x x
  | step {x y z} : ReachIn U x y → U z → G.adj y z → ReachIn U x z

theorem reachIn_fst_mem {U : V n → Prop} {x y : V n} (h : G.ReachIn U x y) : U x := by
  induction h with
  | refl hx => exact hx
  | step _ _ _ ih => exact ih

theorem reachIn_snd_mem {U : V n → Prop} {x y : V n} (h : G.ReachIn U x y) : U y := by
  induction h with
  | refl hx => exact hx
  | step _ hz _ _ => exact hz

theorem reachIn_trans {U : V n → Prop} {x y z : V n}
    (h1 : G.ReachIn U x y) (h2 : G.ReachIn U y z) : G.ReachIn U x z := by
  induction h2 with
  | refl _ => exact h1
  | step _ hzm hadj ih => exact ReachIn.step ih hzm hadj

theorem reachIn_symm {U : V n → Prop} {x y : V n} (h : G.ReachIn U x y) : G.ReachIn U y x := by
  induction h with
  | refl hx => exact ReachIn.refl hx
  | step hxy hzm hadj ih =>
    have hstep : G.ReachIn U _ _ :=
      ReachIn.step (ReachIn.refl hzm) (G.reachIn_snd_mem hxy) (G.adj_symm hadj)
    exact G.reachIn_trans hstep ih

theorem reachIn_mono {U W : V n → Prop} (hsub : ∀ x, U x → W x) {x y : V n}
    (h : G.ReachIn U x y) : G.ReachIn W x y := by
  induction h with
  | refl hx => exact ReachIn.refl (hsub _ hx)
  | step _ hz hadj ih => exact ReachIn.step ih (hsub _ hz) hadj

/-- Adjacency chain along a list of vertices. -/
def AdjChain : List (V n) → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => G.adj x y ∧ AdjChain (y :: rest)

/-- First and last vertex extractors. -/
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
  | cons y ys => rfl

theorem lastOpt_append_cons {α : Type _} (pre : List α) (x : α) (post : List α) :
    lastOpt (pre ++ x :: post) = lastOpt (x :: post) := by
  induction pre with
  | nil => rfl
  | cons y ys ih =>
    cases ys with
    | nil => rfl
    | cons z zs => exact ih

theorem adjChain_append_right (pre : List (V n)) (x : V n) (post : List (V n))
    (h : G.AdjChain (pre ++ x :: post)) : G.AdjChain (x :: post) := by
  induction pre with
  | nil => exact h
  | cons y ys ih =>
    cases ys with
    | nil => exact h.2
    | cons z zs => exact ih h.2

theorem adjChain_snoc (l : List (V n)) (y z : V n) (hl : lastOpt l = some y)
    (hc : G.AdjChain l) (hadj : G.adj y z) : G.AdjChain (l ++ [z]) := by
  induction l with
  | nil => simp [lastOpt] at hl
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [lastOpt] at hl
      cases hl
      exact ⟨hadj, trivial⟩
    | cons b bs =>
      have hl' : lastOpt (b :: bs) = some y := hl
      exact ⟨hc.1, ih hl' hc.2⟩

theorem lastOpt_snoc {α : Type _} (l : List α) (z : α) : lastOpt (l ++ [z]) = some z := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs => exact ih

theorem firstOpt_snoc_of_ne_nil {α : Type _} (l : List α) (hl : l ≠ []) (z : α) :
    firstOpt (l ++ [z]) = firstOpt l := by
  cases l with
  | nil => exact False.elim (hl rfl)
  | cons _ _ => rfl

theorem reachIn_exists_walk {U : V n → Prop} {u v : V n} (h : G.ReachIn U u v) :
    ∃ w : List (V n), w ≠ [] ∧ firstOpt w = some u ∧ lastOpt w = some v ∧
      (∀ z ∈ w, U z) ∧ G.AdjChain w := by
  induction h with
  | refl hx =>
    exact ⟨[_], by simp, rfl, rfl, fun z hz => by simp at hz; subst hz; exact hx, trivial⟩
  | step hxy hz hadj ih =>
    rcases ih with ⟨w, hwne, hfst, hlst, hmem, hchain⟩
    refine ⟨w ++ [_], by cases w <;> simp, ?_, lastOpt_snoc w _, ?_, G.adjChain_snoc w _ _ hlst hchain hadj⟩
    · rw [firstOpt_snoc_of_ne_nil w hwne _]; exact hfst
    · intro a ha
      rw [List.mem_append] at ha
      rcases ha with ha | ha
      · exact hmem a ha
      · simp at ha; subst ha; exact hz

/-- A simple path in `U` from `u` to `v`: nonempty, duplicate-free, vertices in `U`, edges in `G`. -/
def IsSimplePathIn (U : V n → Prop) (p : List (V n)) (u v : V n) : Prop :=
  p ≠ [] ∧ p.Nodup ∧ firstOpt p = some u ∧ lastOpt p = some v ∧ (∀ z ∈ p, U z) ∧ G.AdjChain p

theorem walk_to_simple_path_len (U : V n → Prop) :
    ∀ k : Nat, ∀ w : List (V n), w.length = k → w ≠ [] → (∀ z ∈ w, U z) → G.AdjChain w →
      ∃ p : List (V n), p.Nodup ∧ (∀ z ∈ p, z ∈ w) ∧ firstOpt p = firstOpt w ∧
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
          rw [← hlen, hxs]
          simp [w', List.length_append, List.length_cons]
          omega
        have hw'_mem : ∀ z ∈ w', U z := by
          intro z hz
          apply hmem
          simp only [w', List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact List.mem_cons_self
          · rw [hxs]
            exact List.mem_cons_of_mem x (List.mem_append_right pre (List.mem_cons_of_mem x hz))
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
          have hxs_len : (y :: ys).length < k := by
            rw [← hlen]; simp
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
            | cons p0 ps =>
              simp only [firstOpt] at hp_fst
              have hp0 : p0 = y := Option.some.inj hp_fst
              subst hp0
              exact ⟨hchain.1, hp_chain⟩

theorem exists_simple_path_of_reachIn {U : V n → Prop} {u v : V n} (h : G.ReachIn U u v) :
    ∃ p : List (V n), G.IsSimplePathIn U p u v := by
  rcases G.reachIn_exists_walk h with ⟨w, hwne, hfst, hlst, hmem, hchain⟩
  rcases G.walk_to_simple_path_len U w.length w rfl hwne hmem hchain with
    ⟨p, hpnodup, hpsub, hpfst, hplst, hpchain⟩
  have hpne : p ≠ [] := by
    intro h0
    have hbad : some u = none := by rw [← hfst, ← hpfst, h0]; rfl
    cases hbad
  exact ⟨p, hpne, hpnodup, hpfst.trans hfst, hplst.trans hlst, fun z hz => hmem z (hpsub z hz), hpchain⟩

/-! ### Connectedness, Vertex Cuts, Components & Connectivity -/

def ConnectedIn (U : V n → Prop) : Prop :=
  (∃ x, U x) ∧ ∀ x y, U x → U y → G.ReachIn U x y

def IsConnected : Prop := G.ConnectedIn (fun _ => True)

def IsVertexCutIn (U S : V n → Prop) : Prop :=
  ∃ x y, U x ∧ ¬ S x ∧ U y ∧ ¬ S y ∧ ¬ G.ReachIn (fun z => U z ∧ ¬ S z) x y

def IsVertexCut (S : V n → Prop) : Prop := G.IsVertexCutIn (fun _ => True) S

/-- `HasConnectivityIn U k`: no vertex cut in `U` has size `< k`, and there exists an explicit
vertex cut `S ⊆ U` of size `k` (capturing `κ(G[U]) = k` whenever `G[U]` admits a vertex cut). -/
def HasConnectivityIn (U : V n → Prop) (k : Nat) : Prop :=
  (∀ S : V n → Prop, G.IsVertexCutIn U S → k ≤ cardV n S) ∧
  (∃ S : V n → Prop, (∀ x, S x → U x) ∧ G.IsVertexCutIn U S ∧ cardV n S = k)

def HasConnectivity (k : Nat) : Prop := G.HasConnectivityIn (fun _ => True) k

def CompOf (U S : V n → Prop) (x : V n) : V n → Prop :=
  fun y => G.ReachIn (fun z => U z ∧ ¬ S z) x y

theorem compOf_mem_self {U S : V n → Prop} {x : V n} (hx : U x) (hns : ¬ S x) :
    G.CompOf U S x x :=
  ReachIn.refl ⟨hx, hns⟩

theorem compOf_subset {U S : V n → Prop} {x y : V n} (h : G.CompOf U S x y) : U y ∧ ¬ S y :=
  G.reachIn_snd_mem h

theorem compOf_symm {U S : V n → Prop} {x y : V n} (h : G.CompOf U S x y) : G.CompOf U S y x :=
  G.reachIn_symm h

theorem compOf_trans {U S : V n → Prop} {x y z : V n}
    (h1 : G.CompOf U S x y) (h2 : G.CompOf U S y z) : G.CompOf U S x z :=
  G.reachIn_trans h1 h2

theorem compOf_lift {U S : V n → Prop} (x : V n) :
    ∀ {a b : V n}, G.ReachIn (fun w => U w ∧ ¬ S w) a b →
      G.CompOf U S x a → G.ReachIn (G.CompOf U S x) a b := by
  intro a b hab hxa
  induction hab with
  | refl _ => exact ReachIn.refl hxa
  | step ha' hbw hadj ih =>
    have ha'' : G.CompOf U S x _ :=
      G.reachIn_trans hxa ha'
    have hxb : G.CompOf U S x _ :=
      G.reachIn_trans ha'' (ReachIn.step (ReachIn.refl (G.reachIn_snd_mem ha'')) hbw hadj)
    exact ReachIn.step ih hxb hadj

theorem compOf_connected {U S : V n → Prop} {x : V n} (hx : U x) (hns : ¬ S x) :
    G.ConnectedIn (G.CompOf U S x) := by
  refine ⟨⟨x, G.compOf_mem_self hx hns⟩, ?_⟩
  intro y z hy hz
  have hyx : G.ReachIn (G.CompOf U S x) y x :=
    G.reachIn_symm (G.compOf_lift x hy (G.compOf_mem_self hx hns))
  have hxz : G.ReachIn (G.CompOf U S x) x z :=
    G.compOf_lift x hz (G.compOf_mem_self hx hns)
  exact G.reachIn_trans hyx hxz

theorem compOf_closed {U S : V n → Prop} {x y z : V n}
    (hy : G.CompOf U S x y) (hzU : U z) (hznS : ¬ S z) (hadj : G.adj y z) :
    G.CompOf U S x z :=
  ReachIn.step hy ⟨hzU, hznS⟩ hadj

/-- `ComponentDecomp G U S r` witnesses that `U \ S` partitions into `r` connected components
represented by `reps : Fin r → V n`. -/
structure ComponentDecomp (U S : V n → Prop) (r : Nat) where
  reps : Fin r → V n
  mem : ∀ i, U (reps i) ∧ ¬ S (reps i)
  disjoint : ∀ i j, G.CompOf U S (reps i) (reps j) → i = j
  cover : ∀ y, U y ∧ ¬ S y → ∃ i, G.CompOf U S (reps i) y

def ComponentDecomp.CompPiece {G : BipGraph n} {U S : V n → Prop} {r : Nat}
    (cd : G.ComponentDecomp U S r) (i : Fin r) : V n → Prop :=
  G.CompOf U S (cd.reps i)

theorem ComponentDecomp.piece_disjoint {G : BipGraph n} {U S : V n → Prop} {r : Nat}
    (cd : G.ComponentDecomp U S r) {y : V n} {i j : Fin r}
    (hi : cd.CompPiece i y) (hj : cd.CompPiece j y) : i = j :=
  cd.disjoint i j (G.compOf_trans hi (G.compOf_symm hj))

theorem ComponentDecomp.piece_nonempty {G : BipGraph n} {U S : V n → Prop} {r : Nat}
    (cd : G.ComponentDecomp U S r) (i : Fin r) : ∃ x, cd.CompPiece i x :=
  ⟨cd.reps i, G.compOf_mem_self (cd.mem i).1 (cd.mem i).2⟩

theorem ComponentDecomp.piece_connected {G : BipGraph n} {U S : V n → Prop} {r : Nat}
    (cd : G.ComponentDecomp U S r) (i : Fin r) : G.ConnectedIn (cd.CompPiece i) :=
  G.compOf_connected (cd.mem i).1 (cd.mem i).2

theorem ComponentDecomp.piece_closed {G : BipGraph n} {U S : V n → Prop} {r : Nat}
    (cd : G.ComponentDecomp U S r) (i : Fin r) {y z : V n}
    (hy : cd.CompPiece i y) (hz : U z) (hadj : G.adj y z) :
    S z ∨ cd.CompPiece i z := by
  by_cases hsz : S z
  · exact Or.inl hsz
  · exact Or.inr (G.compOf_closed hy hz hsz hadj)

/-- Constructive finite greedy decomposition of `U \ S` into connected component representatives. -/
noncomputable def buildCompReps (U S : V n → Prop) : List (V n) → List (V n)
  | [] => []
  | x :: xs =>
    let reps := buildCompReps U S xs
    if U x ∧ ¬ S x ∧ ∀ r ∈ reps, ¬ G.CompOf U S r x then x :: reps else reps

theorem buildCompReps_spec (U S : V n → Prop) (l : List (V n)) :
    (∀ r ∈ G.buildCompReps U S l, r ∈ l ∧ U r ∧ ¬ S r) ∧
    (G.buildCompReps U S l).Nodup ∧
    (∀ r₁ ∈ G.buildCompReps U S l, ∀ r₂ ∈ G.buildCompReps U S l, G.CompOf U S r₁ r₂ → r₁ = r₂) ∧
    (∀ y ∈ l, U y ∧ ¬ S y → ∃ r ∈ G.buildCompReps U S l, G.CompOf U S r y) := by
  induction l with
  | nil =>
    refine ⟨fun _ h => False.elim (List.not_mem_nil h), List.nodup_nil,
      fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons x xs ih =>
    rcases ih with ⟨hmem, hnodup, hdisj, hcov⟩
    dsimp only [buildCompReps]
    split
    · rename_i hcond
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro r hr
        rw [List.mem_cons] at hr
        rcases hr with rfl | hrs
        · exact ⟨List.mem_cons_self, hcond.1, hcond.2.1⟩
        · have h := hmem r hrs
          exact ⟨List.mem_cons_of_mem x h.1, h.2⟩
      · refine List.nodup_cons.mpr ⟨?_, hnodup⟩
        intro hxrep
        exact hcond.2.2 x hxrep (G.compOf_mem_self hcond.1 hcond.2.1)
      · intro r₁ hr₁ r₂ hr₂ hcomp
        rw [List.mem_cons] at hr₁ hr₂
        rcases hr₁ with rfl | hr₁ <;> rcases hr₂ with rfl | hr₂
        · rfl
        · exact False.elim (hcond.2.2 r₂ hr₂ (G.compOf_symm hcomp))
        · exact False.elim (hcond.2.2 r₁ hr₁ hcomp)
        · exact hdisj r₁ hr₁ r₂ hr₂ hcomp
      · intro y hy hyUS
        rw [List.mem_cons] at hy
        rcases hy with rfl | hys
        · exact ⟨y, List.mem_cons_self, G.compOf_mem_self hyUS.1 hyUS.2⟩
        · rcases hcov y hys hyUS with ⟨r, hr, hcomp⟩
          exact ⟨r, List.mem_cons_of_mem x hr, hcomp⟩
    · rename_i hcond
      refine ⟨?_, hnodup, hdisj, ?_⟩
      · intro r hr
        have h := hmem r hr
        exact ⟨List.mem_cons_of_mem x h.1, h.2⟩
      · intro y hy hyUS
        rw [List.mem_cons] at hy
        rcases hy with rfl | hys
        · exact Classical.byContradiction fun hnone =>
            hcond ⟨hyUS.1, hyUS.2, fun r hr hc => hnone ⟨r, hr, hc⟩⟩
        · exact hcov y hys hyUS

theorem nodup_getElem_inj {α : Type _} :
    ∀ {l : List α}, l.Nodup → ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length), l[i] = l[j] → i = j
  | [], _, i, _, hi, _, _ => absurd hi (Nat.not_lt_zero i)
  | x :: xs, hl, 0, 0, _, _, _ => rfl
  | x :: xs, hl, 0, j + 1, _, hj, heq => by
    rw [List.nodup_cons] at hl
    exfalso
    have hj' : j < xs.length := Nat.lt_of_succ_lt_succ hj
    have hmem : xs[j]'hj' ∈ xs := List.getElem_mem hj'
    have hEq : x = xs[j]'hj' := heq
    exact hl.1 (hEq ▸ hmem)
  | x :: xs, hl, i + 1, 0, hi, _, heq => by
    rw [List.nodup_cons] at hl
    exfalso
    have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
    have hmem : xs[i]'hi' ∈ xs := List.getElem_mem hi'
    have hEq : xs[i]'hi' = x := heq
    exact hl.1 (hEq ▸ hmem)
  | x :: xs, hl, i + 1, j + 1, hi, hj, heq => by
    rw [List.nodup_cons] at hl
    have hij := nodup_getElem_inj hl.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq
    omega

theorem exists_componentDecomp (U S : V n → Prop) :
    ∃ r : Nat, Nonempty (G.ComponentDecomp U S r) := by
  let reps := G.buildCompReps U S (allV n)
  rcases G.buildCompReps_spec U S (allV n) with ⟨hmem, hnodup, hdisj, hcov⟩
  refine ⟨reps.length, ⟨{
    reps := fun i => reps[i.1]'(i.2)
    mem := fun i => (hmem _ (List.getElem_mem i.2)).2
    disjoint := fun i j hij => by
      have heq := hdisj _ (List.getElem_mem i.2) _ (List.getElem_mem j.2) hij
      exact Fin.ext (nodup_getElem_inj hnodup i.2 j.2 heq)
    cover := fun y hy => by
      rcases hcov y (mem_allV y) hy with ⟨r, hr, hc⟩
      rcases List.mem_iff_getElem.mp hr with ⟨k, hk, hkr⟩
      exact ⟨⟨k, hk⟩, hkr ▸ hc⟩
  }⟩⟩

theorem ComponentDecomp.two_le_of_cut {U S : V n → Prop} {r : Nat}
    (cd : G.ComponentDecomp U S r) (hcut : G.IsVertexCutIn U S) : 2 ≤ r := by
  rcases hcut with ⟨x, y, hxU, hxnS, hyU, hynS, hnreach⟩
  rcases cd.cover x ⟨hxU, hxnS⟩ with ⟨ix, hix⟩
  rcases cd.cover y ⟨hyU, hynS⟩ with ⟨iy, hiy⟩
  have hne : ix ≠ iy := by
    intro heq
    subst heq
    exact hnreach (G.compOf_trans (G.compOf_symm hix) hiy)
  exact Classical.byContradiction fun hlt => by
    have h0 : ix.1 = 0 := by omega
    have h1 : iy.1 = 0 := by omega
    exact hne (Fin.ext (h0.trans h1.symm))

theorem isVertexCutIn_of_two_comps {U S : V n → Prop} {r : Nat}
    (cd : G.ComponentDecomp U S r) (hr : 2 ≤ r) : G.IsVertexCutIn U S := by
  let i0 : Fin r := ⟨0, by omega⟩
  let i1 : Fin r := ⟨1, by omega⟩
  refine ⟨cd.reps i0, cd.reps i1, (cd.mem i0).1, (cd.mem i0).2, (cd.mem i1).1, (cd.mem i1).2, ?_⟩
  intro hreach
  have heq := cd.disjoint i0 i1 hreach
  have : (0 : Nat) = 1 := Fin.ext_iff.mp heq
  omega

theorem min_cut_touches_every_component {U S : V n → Prop} {k r : Nat}
    (hκ : G.HasConnectivityIn U k) (cd : G.ComponentDecomp U S r)
    (hcard : cardV n S = k) (hr : 2 ≤ r) :
    ∀ s, S s → ∀ i : Fin r, ∃ w, cd.CompPiece i w ∧ G.adj s w := by
  intro s hs i
  exact Classical.byContradiction fun hnone => by
    let S' : V n → Prop := fun x => S x ∧ x ≠ s
    have hno_adj : ∀ w, cd.CompPiece i w → ¬ G.adj w s := by
      intro w hw hadj
      exact hnone ⟨w, hw, G.adj_symm hadj⟩
    have hstay : ∀ {x y : V n},
        G.ReachIn (fun z => U z ∧ ¬ S' z) x y → cd.CompPiece i x → cd.CompPiece i y := by
      intro x y hreach hxi
      induction hreach with
      | refl _ => exact hxi
      | step hab' hz hadj ih =>
        rename_i y z
        have hns : ¬ S z := by
          intro hsz
          have heq : z = s := Classical.byContradiction fun hne => hz.2 ⟨hsz, hne⟩
          exact hno_adj y ih (heq ▸ hadj)
        exact G.compOf_closed ih hz.1 hns hadj
    have hj_ex : ∃ j : Fin r, j ≠ i := by
      by_cases hi0 : i.1 = 0
      · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
        have hval : (1 : Nat) = i.1 := Fin.ext_iff.mp h
        omega
      · refine ⟨⟨0, by omega⟩, fun h => ?_⟩
        have hval : (0 : Nat) = i.1 := Fin.ext_iff.mp h
        omega
    rcases hj_ex with ⟨j, hji⟩
    have hcut' : G.IsVertexCutIn U S' := by
      refine ⟨cd.reps i, cd.reps j, (cd.mem i).1, fun h => (cd.mem i).2 h.1,
        (cd.mem j).1, fun h => (cd.mem j).2 h.1, ?_⟩
      intro hreach
      have hj_in_i : cd.CompPiece i (cd.reps j) :=
        hstay hreach (G.compOf_mem_self (cd.mem i).1 (cd.mem i).2)
      exact hji (cd.disjoint i j hj_in_i).symm
    have hge := hκ.1 S' hcut'
    have hlt : cardV n S' < cardV n S := by
      apply cardV_strict_mono
      · intro x hx; exact hx.1
      · exact ⟨s, fun h => h.2 rfl, hs⟩
    omega

theorem exists_edge_crossing_cut {U X : V n → Prop}
    (hconn : G.ConnectedIn U) (hXsub : ∀ x, X x → U x)
    (hXne : ∃ x, X x) (hcompne : ∃ y, U y ∧ ¬ X y) :
    ∃ u w, X u ∧ U w ∧ ¬ X w ∧ G.adj u w := by
  rcases hXne with ⟨x₀, hx₀⟩
  rcases hcompne with ⟨y₀, hy₀, hny₀⟩
  have hreach : G.ReachIn U x₀ y₀ := hconn.2 x₀ y₀ (hXsub x₀ hx₀) hy₀
  suffices h : ∀ {a b : V n}, G.ReachIn U a b → X a → ¬ X b →
      ∃ u w, X u ∧ U w ∧ ¬ X w ∧ G.adj u w by
    exact h hreach hx₀ hny₀
  intro a b hab hxa hnb
  induction hab with
  | refl _ => exact False.elim (hnb hxa)
  | step hab' hz hadj ih =>
    rename_i y z
    by_cases hy : X y
    · exact ⟨y, z, hy, hz, hnb, hadj⟩
    · exact ih hy

theorem exists_edge_from_component_to_cut {U S : V n → Prop} {r : Nat}
    (hconn : G.ConnectedIn U) (cd : G.ComponentDecomp U S r) (hr : 2 ≤ r) (i : Fin r) :
    ∃ u s, cd.CompPiece i u ∧ S s ∧ U s ∧ G.adj u s := by
  let j : Fin r := if h : i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hji : j ≠ i := by
    by_cases h : i.1 = 0
    · simp only [j, h, dite_true]
      intro heq
      have : (1 : Nat) = i.1 := Fin.ext_iff.mp heq
      omega
    · simp only [j, h, dite_false]
      intro heq
      have : (0 : Nat) = i.1 := Fin.ext_iff.mp heq
      omega
  rcases G.exists_edge_crossing_cut hconn
    (fun x hx => (G.compOf_subset hx).1)
    (cd.piece_nonempty i)
    ⟨cd.reps j, (cd.mem j).1, fun hc => hji (cd.disjoint i j hc).symm⟩ with
    ⟨u, s, hu, hsU, hncomp, hadj⟩
  rcases cd.piece_closed i hu hsU hadj with hs | hcomp
  · exact ⟨u, s, hu, hs, hsU, hadj⟩
  · exact False.elim (hncomp hcomp)

theorem hasConnectivityIn_del_vertex_ge {k : Nat} (hk : 1 ≤ k)
    (hκ : G.HasConnectivity k) (v : V n)
    {S : V n → Prop} (hcut : G.IsVertexCutIn (fun x => x ≠ v) S) :
    k - 1 ≤ cardV n S := by
  let S' : V n → Prop := fun x => S x ∨ x = v
  have hcut' : G.IsVertexCut S' := by
    rcases hcut with ⟨x, y, hxv, hnxS, hyv, hnyS, hnreach⟩
    refine ⟨x, y, trivial, fun h => h.elim hnxS hxv, trivial, fun h => h.elim hnyS hyv, ?_⟩
    intro hreach
    apply hnreach
    have mono : ∀ z, (True ∧ ¬ S' z) → (z ≠ v ∧ ¬ S z) := by
      intro z ⟨_, hns'⟩
      exact ⟨fun heq => hns' (Or.inr heq), fun hs => hns' (Or.inl hs)⟩
    exact G.reachIn_mono mono hreach
  have hge := hκ.1 S' hcut'
  have hle : cardV n S' ≤ cardV n S + 1 := by
    have hu := cardV_union_add_inter S (fun x => x = v)
    have h1 := cardV_singleton v
    have hS' : cardV n S' = cardV n (fun x => S x ∨ x = v) := rfl
    omega
  omega

theorem hasConnectivityIn_del_vertex_of_deg {ℓ : Nat}
    (hreg : G.IsRegular ℓ) (hℓ : 2 ≤ ℓ) (hn : ℓ + 1 ≤ n)
    (hκ : G.HasConnectivity ℓ) (v : V n) :
    G.HasConnectivityIn (fun x => x ≠ v) (ℓ - 1) := by
  constructor
  · intro S hcut
    exact G.hasConnectivityIn_del_vertex_ge (by omega) hκ v hcut
  · have hdeg_pos : 0 < G.deg v := by rw [hreg v]; omega
    rcases cardV_pos_iff.mp (by simpa [deg] using hdeg_pos) with ⟨u, hvu⟩
    have huv : G.adj u v := G.adj_symm hvu
    have huv_ne : u ≠ v := fun heq => G.adj_irrefl u (heq ▸ huv)
    let S : V n → Prop := fun x => x ≠ v ∧ G.adj u x
    have hS_sub : ∀ x, S x → x ≠ v := fun _ hx => hx.1
    have hS_card : cardV n S = ℓ - 1 := by
      have hsplit := cardV_add_compl (fun x => G.adj u x) (fun x => x = v)
      have h0 : cardV n (fun x => G.adj u x ∧ x = v) = 1 := by
        rw [← cardV_singleton v]
        exact cardV_congr (fun x => ⟨fun h => h.2, fun heq => ⟨heq ▸ huv, heq⟩⟩)
      have h1 : cardV n (fun x => G.adj u x ∧ ¬ (x = v)) = cardV n S :=
        cardV_congr (fun x => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩)
      have hd : cardV n (fun x => G.adj u x) = ℓ := by simpa [deg] using hreg u
      rw [h0, h1, hd] at hsplit
      omega
    have hy_ex : ∃ y, y ≠ v ∧ y ≠ u ∧ ¬ G.adj u y := by
      let B : V n → Prop := fun x => x = v ∨ x = u ∨ S x
      have hB : cardV n B ≤ ℓ + 1 := by
        have hvu' : cardV n (fun x => x = v ∨ x = u) ≤ 2 := by
          have := cardV_union_add_inter (fun x => x = v) (fun x => x = u)
          rw [cardV_singleton, cardV_singleton] at this
          omega
        have hB' : cardV n B ≤ cardV n (fun x => x = v ∨ x = u) + cardV n S := by
          have hu := cardV_union_add_inter (fun x => x = v ∨ x = u) S
          have heq : cardV n B = cardV n (fun x => (x = v ∨ x = u) ∨ S x) :=
            cardV_congr (fun x => by
              constructor
              · rintro (h | h | h); exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr h
              · rintro ((h | h) | h); exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h))
          omega
        omega
      have hlt : cardV n B < 2 * n := by omega
      have hc := cardV_compl B
      have hpos : 0 < cardV n (fun x => ¬ B x) := by omega
      rcases cardV_pos_iff.mp hpos with ⟨y, hny⟩
      refine ⟨y, fun heq => hny (Or.inl heq), fun heq => hny (Or.inr (Or.inl heq)), fun hadj => ?_⟩
      exact hny (Or.inr (Or.inr ⟨fun heq => hny (Or.inl heq), hadj⟩))
    rcases hy_ex with ⟨y, hyv, hyu, hnuy⟩
    refine ⟨S, hS_sub, ⟨u, y, huv_ne, fun h => G.adj_irrefl u h.2, hyv, fun h => hnuy h.2, ?_⟩, hS_card⟩
    intro hreach
    have hstay : ∀ {a b : V n}, G.ReachIn (fun z => z ≠ v ∧ ¬ S z) a b → a = u → b = u := by
      intro a b hab ha
      induction hab with
      | refl _ => exact ha
      | step _ hz hadj ih =>
        exfalso
        exact hz.2 ⟨hz.1, ih ▸ hadj⟩
    exact hyu (hstay hreach rfl)

/-- Every complete bipartite graph `K_{n,n}` (`n ≥ 2`) has exact vertex connectivity `κ(K_{n,n}) = n`. -/
theorem isCompleteBipartite_hasConnectivity (hn : 2 ≤ n) (hK : G.IsCompleteBipartite) :
    G.HasConnectivity n := by
  constructor
  · intro S hcut
    exact Classical.byContradiction fun hlt => by
      have hcard : cardFin n (fun a => S (.inl a)) + cardFin n (fun b => S (.inr b)) < n := by
        have hadd := cardV_eq_add S; omega
      have hcA := cardFin_compl (fun a => S (.inl a))
      have hcB := cardFin_compl (fun b => S (.inr b))
      rcases cardFin_pos_iff.mp (by omega : 0 < cardFin n (fun a => ¬ S (.inl a))) with ⟨a₀, ha₀⟩
      rcases cardFin_pos_iff.mp (by omega : 0 < cardFin n (fun b => ¬ S (.inr b))) with ⟨b₀, hb₀⟩
      have hreach_b0 : ∀ z : V n, ¬ S z → G.ReachIn (fun w => True ∧ ¬ S w) z (.inr b₀) := by
        intro z hz
        cases z with
        | inl a =>
          exact ReachIn.step (ReachIn.refl ⟨trivial, hz⟩) ⟨trivial, hb₀⟩ ((G.adj_inl_inr a b₀).mpr (hK a b₀))
        | inr b =>
          have h1 : G.ReachIn (fun w => True ∧ ¬ S w) (.inr b) (.inl a₀) :=
            ReachIn.step (ReachIn.refl ⟨trivial, hz⟩) ⟨trivial, ha₀⟩ ((G.adj_inr_inl b a₀).mpr (hK a₀ b))
          exact ReachIn.step h1 ⟨trivial, hb₀⟩ ((G.adj_inl_inr a₀ b₀).mpr (hK a₀ b₀))
      rcases hcut with ⟨x, y, _, hxnS, _, hynS, hnreach⟩
      exact hnreach (G.reachIn_trans (hreach_b0 x hxnS) (G.reachIn_symm (hreach_b0 y hynS)))
  · let S : V n → Prop := fun x => match x with | .inl _ => True | .inr _ => False
    have hScard : cardV n S = n := by
      rw [cardV_eq_add]
      have hA : cardFin n (fun a => S (.inl a)) = n := cardFin_true n
      have hB : cardFin n (fun b => S (.inr b)) = 0 := cardFin_eq_zero_iff.mpr (fun _ h => h)
      omega
    let b₀ : Fin n := ⟨0, by omega⟩
    let b₁ : Fin n := ⟨1, by omega⟩
    have hb_ne : b₀ ≠ b₁ := fun h => by
      have : (0 : Nat) = 1 := congrArg Fin.val h; omega
    refine ⟨S, fun _ _ => trivial, ⟨.inr b₀, .inr b₁, trivial, id, trivial, id, ?_⟩, hScard⟩
    intro hreach
    have hstay : ∀ {u w : V n}, G.ReachIn (fun z => True ∧ ¬ S z) u w → u = .inr b₀ → w = .inr b₀ := by
      intro u w hr hu
      induction hr with
      | refl _ => exact hu
      | step _ hz hadj ih =>
        subst hu
        rw [ih] at hadj
        cases ‹V n› with
        | inl _ => exact False.elim (hz.2 trivial)
        | inr _ => exact False.elim hadj
    exact hb_ne (Sum.inr.inj (hstay hreach rfl).symm)

end Basic
end BipGraph
end GorskyKuske

