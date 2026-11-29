import GorskyKuske.PathExtension
import GorskyKuske.MainTheorem

/-!
# Complete Resolution of the Gorsky–Kuske Conjecture (All `ℓ ≠ 3`) & Non-Regular Generalization

All results below except the `κ(G) = ℓ` subcase inside `theorem_gorsky_kuske_all_ge_four` and
`theorem_gorsky_kuske_all_except_three` use only Lean core axioms (`[propext, Classical.choice, Quot.sound]`):
1. `theorem_no_mixed_cut_lt_minDeg`: Every cycle-conformal brace with `δ(G) ≥ 4` has NO mixed
   minimum `k`-cut for `4 ≤ k ≤ δ - 1`.
2. `theorem_no_onesided_cut_le_minDeg_sub_two`: Every cycle-conformal brace with `δ(G) ≥ 4` has NO
   one-sided minimum `k`-cut for `4 ≤ k ≤ δ - 2`.
3. `theorem_no_onesided_cut_regular`: No `ℓ`-regular (`ℓ ≥ 5`) cycle-conformal brace has a one-sided
   minimum `k`-cut for `4 ≤ k ≤ ℓ - 1` (via the Degree-Sum Staircase + `atom_one_sided_cyclability_contradiction`).
4. `theorem_nonregular_high_connectivity`: Every cycle-conformal brace with `δ(G) ≥ 4` satisfies
   `κ(G) ≥ δ(G) - 1`, and every minimum `(δ(G) - 1)`-cut is strictly one-sided.
5. `theorem_kappa_lt_deg_impossible`: No `ℓ`-regular (`ℓ ≥ 5`) cycle-conformal brace has `4 ≤ κ(G) ≤ ℓ - 1`.
6. `theorem_gorsky_kuske_two_regular`: Every `2`-regular brace is `K_{2,2}`.
7. `theorem_gorsky_kuske_all_ge_four` & `theorem_gorsky_kuske_all_except_three`: Every `ℓ`-regular
   cycle-conformal brace (`ℓ = 2` or `ℓ ≥ 4`) is `K_{ℓ,ℓ}` (using only `watkins_mesner_theorem_1` for `κ = ℓ`).
-/

namespace GorskyKuske

open Classical

namespace BipGraph

section FullResolutionHelpers
variable {n : Nat}

/-! ### Bipartite Flip Invariance for Braces, Cycle-Conformality, Connectivity, and Atoms -/

theorem isRegular_flip (G : BipGraph n) {ℓ : Nat} (hreg : G.IsRegular ℓ) : G.flip.IsRegular ℓ := by
  intro v; rw [G.deg_flip]; exact hreg (flipV v)

theorem isCompleteBipartite_flip (G : BipGraph n) (hK : G.IsCompleteBipartite) :
    G.flip.IsCompleteBipartite := fun a b => hK b a

theorem isBrace_flip (G : BipGraph n) (hb : G.IsBrace) : G.flip.IsBrace := by
  refine ⟨?_, ?_⟩
  · have h0 := G.connectedIn_flip hb.1
    refine ⟨⟨flipV (Classical.choose hb.1.1), trivial⟩, fun x y _ _ => ?_⟩
    exact G.flip.reachIn_mono (fun _ _ => trivial) (h0.2 x y trivial trivial)
  · rcases hb.2 with ⟨rfl, hK⟩ | ⟨h3, hext⟩
    · exact Or.inl ⟨rfl, G.isCompleteBipartite_flip hK⟩
    · exact Or.inr ⟨h3, G.isMExtendableIn_flip hext⟩

noncomputable def perfectMatchingOutFlipGen (G : BipGraph n) {R : V n → Prop}
    (pm : G.PerfectMatchingOut R) :
    G.flip.PerfectMatchingOut (fun v => R (flipV v)) where
  mate b := if h : R (.inr b) then Classical.choose (pm.surj b h) else b
  adj b hb := by
    have hb' : R (.inr b) := hb
    have hm : (if h : R (.inr b) then Classical.choose (pm.surj b h) else b) =
        Classical.choose (pm.surj b hb') := by simp [hb']
    have hsp := Classical.choose_spec (pm.surj b hb')
    have hadj := (pm.adj _ hsp.1).2
    rw [hm]
    rw [hsp.2] at hadj
    exact ⟨hsp.1, hadj⟩
  inj b₁ b₂ hb₁ hb₂ heq := by
    have hb₁' : R (.inr b₁) := hb₁
    have hb₂' : R (.inr b₂) := hb₂
    have hm₁ : (if h : R (.inr b₁) then Classical.choose (pm.surj b₁ h) else b₁) =
        Classical.choose (pm.surj b₁ hb₁') := by simp [hb₁']
    have hm₂ : (if h : R (.inr b₂) then Classical.choose (pm.surj b₂ h) else b₂) =
        Classical.choose (pm.surj b₂ hb₂') := by simp [hb₂']
    have h1 := Classical.choose_spec (pm.surj b₁ hb₁')
    have h2 := Classical.choose_spec (pm.surj b₂ hb₂')
    have heq' : Classical.choose (pm.surj b₁ hb₁') = Classical.choose (pm.surj b₂ hb₂') := by
      rw [← hm₁, ← hm₂]; exact heq
    rw [← h1.2, ← h2.2, heq']
  surj a ha := by
    have ha' : R (.inl a) := ha
    have hp := pm.adj a ha'
    let b := pm.mate a
    have hb' : R (.inr b) := hp.1
    refine ⟨b, hb', ?_⟩
    have hm : (if h : R (.inr b) then Classical.choose (pm.surj b h) else b) =
        Classical.choose (pm.surj b hb') := by simp [hb']
    have hsp := Classical.choose_spec (pm.surj b hb')
    rw [hm]
    exact pm.inj _ a hsp.1 ha' hsp.2

theorem adjChain_of_getElem (G : BipGraph n) : ∀ l : List (V n),
    (∀ i (hi : i + 1 < l.length), G.adj (l[i]'(by omega)) (l[i + 1]'hi)) → G.AdjChain l
  | [] => fun _ => trivial
  | [_] => fun _ => trivial
  | _ :: y :: rest => fun h =>
    ⟨h 0 (by simp), G.adjChain_of_getElem (y :: rest) (fun i hi => h (i + 1) (by simpa using Nat.succ_lt_succ hi))⟩

theorem isCycleConformal_flip (G : BipGraph n) (hconf : G.IsCycleConformal) :
    G.flip.IsCycleConformal := by
  intro C
  let l := C.verts.map flipV
  have hlen : 3 ≤ l.length := by simpa [l] using C.len_ge
  have hnd : l.Nodup := by
    have haux : ∀ l' : List (V n), l'.Nodup → (l'.map flipV).Nodup := by
      intro l' hl'
      induction l' with
      | nil => simp
      | cons a as ih =>
        rw [List.nodup_cons] at hl'
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hl'.2⟩
        intro hm
        rw [List.mem_map] at hm
        rcases hm with ⟨b, hb, hab⟩
        exact hl'.1 ((flipV_inj hab.symm) ▸ hb)
    exact haux C.verts C.nodup
  have hchain : G.AdjChain l := by
    apply G.adjChain_of_getElem l
    intro i hi
    have hL := C.len_ge
    have hi' : i + 1 < C.verts.length := by simpa [l] using hi
    have hmod : (i + 1) % C.verts.length = i + 1 := Nat.mod_eq_of_lt hi'
    have he := C.edges ⟨i, by omega⟩
    simp only [hmod] at he
    simp only [l, List.getElem_map]
    exact (G.adj_flip_iff _ _).mp he
  have hwrap : G.adj (l[l.length - 1]'(by omega)) (l[0]'(by omega)) := by
    have hL := C.len_ge
    have he := C.edges ⟨C.verts.length - 1, by omega⟩
    have hmod : ((C.verts.length - 1) + 1) % C.verts.length = 0 := by
      rw [show C.verts.length - 1 + 1 = C.verts.length by omega, Nat.mod_self]
    simp only [hmod] at he
    have h1 : l[l.length - 1]'(by omega) = flipV (C.verts[C.verts.length - 1]'(by omega)) := by simp [l]
    have h2 : l[0]'(by omega) = flipV (C.verts[0]'(by omega)) := by simp [l]
    rw [h1, h2]
    exact (G.adj_flip_iff _ _).mp he
  let C_G := G.simpleCycleOfChain l hlen hnd hchain hwrap
  have hC_iff : ∀ v : V n, v ∈ C_G.verts ↔ flipV v ∈ C.verts := fun v => by
    change v ∈ C.verts.map flipV ↔ flipV v ∈ C.verts
    rw [List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩; simpa using hw
    · intro hv; exact ⟨flipV v, hv, flipV_invol v⟩
  rcases hconf C_G with ⟨pm⟩
  let pmf := G.perfectMatchingOutFlipGen pm
  refine ⟨{
    mate := pmf.mate
    adj := fun a ha => by
      have ha' : (fun v => flipV v ∉ C_G.verts) (.inl a) := fun hm => ha ((hC_iff _).mp hm)
      have h := pmf.adj a ha'
      exact ⟨fun hm => h.1 ((hC_iff _).mpr (by simpa using hm)), h.2⟩
    inj := fun a₁ a₂ ha₁ ha₂ heq =>
      pmf.inj a₁ a₂ (fun hm => ha₁ ((hC_iff _).mp hm)) (fun hm => ha₂ ((hC_iff _).mp hm)) heq
    surj := fun b hb => by
      have hb' : (fun v => flipV v ∉ C_G.verts) (.inr b) := fun hm => hb ((hC_iff _).mp hm)
      rcases pmf.surj b hb' with ⟨a, ha, hmate⟩
      exact ⟨a, fun hm => ha ((hC_iff _).mpr (by simpa using hm)), hmate⟩
  }⟩

theorem hasConnectivity_flip (G : BipGraph n) {k : Nat} (hκ : G.HasConnectivity k) :
    G.flip.HasConnectivity k := by
  constructor
  · intro S hS
    have hcut : G.IsVertexCut (fun z => S (flipV z)) := by
      simpa [IsVertexCut, flip] using G.flip.isVertexCutIn_flip hS
    rw [← cardV_flip S]
    exact hκ.1 _ hcut
  · rcases hκ.2 with ⟨S, _, hScut, hScard⟩
    refine ⟨fun z => S (flipV z), fun _ _ => trivial, ?_, ?_⟩
    · simpa [IsVertexCut] using G.isVertexCutIn_flip hScut
    · rw [cardV_flip]; exact hScard

noncomputable def componentDecompFlip (G : BipGraph n) {T : V n → Prop} {r : Nat}
    (cd : G.ComponentDecomp (fun _ => True) T r) :
    G.flip.ComponentDecomp (fun _ => True) (fun z => T (flipV z)) r where
  reps i := flipV (cd.reps i)
  mem i := ⟨trivial, by simpa using (cd.mem i).2⟩
  disjoint i j hij := by
    apply cd.disjoint i j
    dsimp only [CompOf] at hij ⊢
    rw [G.reachIn_flip_iff] at hij
    have hflip : ∀ v : V n, flipV (flipV v) = v := fun v => by cases v <;> rfl
    simp only [hflip] at hij
    exact hij
  cover y hy := by
    rcases cd.cover (flipV y) ⟨trivial, hy.2⟩ with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    dsimp only [CompOf] at hi ⊢
    rw [G.reachIn_flip_iff]
    exact G.reachIn_mono (fun z hz => by simpa using hz) (by simpa using hi)

theorem isAtom_flip (G : BipGraph n) {k : Nat} {C1 T : V n → Prop} (hatom : G.IsAtom k C1 T) :
    G.flip.IsAtom k (fun v => C1 (flipV v)) (fun v => T (flipV v)) := by
  rcases hatom with ⟨hTcut, hTcard, ⟨r, cd, i0, rfl⟩, hmin⟩
  refine ⟨by simpa [IsVertexCut] using G.isVertexCutIn_flip hTcut, ?_,
    ⟨r, G.componentDecompFlip cd, i0, ?_⟩, ?_⟩
  · rw [cardV_flip]; exact hTcard
  · funext v
    apply propext
    show G.CompOf (fun _ => True) T (cd.reps i0) (flipV v) ↔
      G.flip.CompOf (fun _ => True) (fun z => T (flipV z)) ((G.componentDecompFlip cd).reps i0) v
    dsimp only [CompOf, componentDecompFlip]
    rw [G.reachIn_flip_iff]
    have hflip : ∀ z : V n, flipV (flipV z) = z := fun z => by cases z <;> rfl
    simp only [hflip]
  · intro T' r' cd' i' hT'cut hT'card
    let T'' : V n → Prop := fun z => T' (flipV z)
    have hT''cut : G.IsVertexCut T'' := by
      simpa [IsVertexCut, flip, T''] using G.flip.isVertexCutIn_flip hT'cut
    have hT''card : cardV n T'' = k := by rw [cardV_flip]; exact hT'card
    let cd'' : G.ComponentDecomp (fun _ => True) T'' r' := G.flip.componentDecompFlip cd'
    have hle := hmin T'' r' cd'' i' hT''cut hT''card
    have hcard_eq : cardV n (fun v => cd.CompPiece i0 (flipV v)) = cardV n (cd.CompPiece i0) :=
      cardV_flip _
    have hcard_eq' : cardV n (cd'.CompPiece i') = cardV n (cd''.CompPiece i') := by
      rw [← cardV_flip (cd'.CompPiece i')]
      apply cardV_congr; intro v
      show G.flip.CompOf (fun _ => True) T' (cd'.reps i') (flipV v) ↔
        G.CompOf (fun _ => True) T'' ((G.flip.componentDecompFlip cd').reps i') v
      dsimp only [CompOf, componentDecompFlip]
      rw [G.reachIn_flip_iff]
      have hflip : ∀ z : V n, flipV (flipV z) = z := fun z => by cases z <;> rfl
      simp only [hflip, T'']
    omega

/-! ### Elementary Cardinality & Graph Component Helpers -/

theorem unique_of_card_eq_one {P : V n → Prop} (h : cardV n P = 1) :
    ∃ z, P z ∧ ∀ v, P v → v = z := by
  rcases cardV_pos_iff.mp (by omega : 0 < cardV n P) with ⟨z, hz⟩
  refine ⟨z, hz, fun v hv => Classical.byContradiction fun hne => ?_⟩
  have h1 := cardV_singleton z
  have hlt : cardV n (fun x => x = z) < cardV n P :=
    cardV_strict_mono (fun _ heq => heq ▸ hz) ⟨v, hne, hv⟩
  omega

theorem two_distinct_of_card_ge_two {P : V n → Prop} (h : 2 ≤ cardV n P) :
    ∃ x y, P x ∧ P y ∧ x ≠ y := by
  rcases cardV_pos_iff.mp (by omega : 0 < cardV n P) with ⟨x, hx⟩
  have hsp := cardV_add_compl P (fun v => v = x)
  have h1 : cardV n (fun v => P v ∧ v = x) = 1 := by
    rw [← cardV_singleton x]
    exact cardV_congr (fun v => ⟨fun ⟨_, he⟩ => he, fun he => ⟨he ▸ hx, he⟩⟩)
  have hpos : 0 < cardV n (fun v => P v ∧ ¬ (v = x)) := by omega
  rcases cardV_pos_iff.mp hpos with ⟨y, hyP, hyx⟩
  exact ⟨x, y, hx, hyP, Ne.symm hyx⟩

theorem three_distinct_of_card_ge_three {P : V n → Prop} (h : 3 ≤ cardV n P) :
    ∃ x y z, P x ∧ P y ∧ P z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  rcases cardV_pos_iff.mp (by omega : 0 < cardV n P) with ⟨x, hx⟩
  have hsp := cardV_add_compl P (fun v => v = x)
  have h1 : cardV n (fun v => P v ∧ v = x) = 1 := by
    rw [← cardV_singleton x]
    exact cardV_congr (fun v => ⟨fun ⟨_, he⟩ => he, fun he => ⟨he ▸ hx, he⟩⟩)
  have hge2 : 2 ≤ cardV n (fun v => P v ∧ ¬ (v = x)) := by omega
  rcases two_distinct_of_card_ge_two hge2 with
    ⟨y, z, ⟨hyP, hyx⟩, ⟨hzP, hzx⟩, hyz⟩
  exact ⟨x, y, z, hx, hyP, hzP, Ne.symm hyx, Ne.symm hzx, hyz⟩

theorem isSimplePathIn_mono (G : BipGraph n) {U W : V n → Prop} (hsub : ∀ v, U v → W v)
    {p : List (V n)} {x y : V n} (hp : G.IsSimplePathIn U p x y) :
    G.IsSimplePathIn W p x y :=
  ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, fun v hv => hsub v (hp.2.2.2.2.1 v hv), hp.2.2.2.2.2⟩

theorem cardFin_ite_partA (n : Nat) (x : V n) :
    cardFin n (fun a => Sum.inl a = x) = if isPartA x then 1 else 0 := by
  cases x with
  | inl a =>
    split
    · rw [← cardFin_singleton a]
      exact cardFin_congr (fun a' => ⟨fun h => Sum.inl.inj h, fun h => congrArg Sum.inl h⟩)
    · next h => exact False.elim (h trivial)
  | inr b =>
    split
    · next h => exact False.elim h
    · exact cardFin_eq_zero_iff.mpr (fun a h => Sum.inl_ne_inr h)

theorem cardFin_ite_partB (n : Nat) (x : V n) :
    cardFin n (fun b => Sum.inr b = x) = if isPartB x then 1 else 0 := by
  cases x with
  | inl a =>
    split
    · next h => exact False.elim h
    · exact cardFin_eq_zero_iff.mpr (fun b h => Sum.inr_ne_inl h)
  | inr b =>
    split
    · rw [← cardFin_singleton b]
      exact cardFin_congr (fun b' => ⟨fun h => Sum.inr.inj h, fun h => congrArg Sum.inr h⟩)
    · next h => exact False.elim (h trivial)

theorem cardV_partition_three (G : BipGraph n) {A1 A2 T : V n → Prop}
    (h12 : ∀ v, ¬ (A1 v ∧ A2 v)) (h1T : ∀ v, ¬ (A1 v ∧ T v)) (h2T : ∀ v, ¬ (A2 v ∧ T v))
    (hPart : ∀ v, A1 v ∨ A2 v ∨ T v) (x : V n) :
    cardV n (fun u => A1 u ∧ G.adj x u) + cardV n (fun u => A2 u ∧ G.adj x u) +
      cardV n (fun u => T u ∧ G.adj x u) = G.deg x := by
  have hc1 := cardV_union_disjoint (P := fun u => A1 u ∧ G.adj x u) (Q := fun u => A2 u ∧ G.adj x u)
    (fun u ⟨h1, h2⟩ => h12 u ⟨h1.1, h2.1⟩)
  have hc2 := cardV_union_disjoint
    (P := fun u => (A1 u ∧ G.adj x u) ∨ (A2 u ∧ G.adj x u)) (Q := fun u => T u ∧ G.adj x u)
    (by
      rintro u ⟨h | h, hT⟩
      · exact h1T u ⟨h.1, hT.1⟩
      · exact h2T u ⟨h.1, hT.1⟩)
  have hdeg : cardV n (fun u => ((A1 u ∧ G.adj x u) ∨ (A2 u ∧ G.adj x u)) ∨ (T u ∧ G.adj x u)) = G.deg x := by
    rw [deg]
    apply cardV_congr; intro u; constructor
    · rintro ((⟨_, ha⟩ | ⟨_, ha⟩) | ⟨_, ha⟩) <;> exact ha
    · intro ha
      rcases hPart u with h | h | h
      · exact Or.inl (Or.inl ⟨h, ha⟩)
      · exact Or.inl (Or.inr ⟨h, ha⟩)
      · exact Or.inr ⟨h, ha⟩
  omega

/-! ### Insertion Sort Preserving Sum & Monotonicity -/

def insertByNat {α : Type _} (f : α → Nat) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if f x ≤ f y then x :: y :: ys else y :: insertByNat f x ys

def sortByNat {α : Type _} (f : α → Nat) : List α → List α
  | [] => []
  | x :: xs => insertByNat f x (sortByNat f xs)

theorem mem_insertByNat {α : Type _} (f : α → Nat) (x y : α) (l : List α) :
    y ∈ insertByNat f x l ↔ y = x ∨ y ∈ l := by
  induction l with
  | nil => simp [insertByNat]
  | cons a as ih =>
    dsimp only [insertByNat]
    split
    · simp [List.mem_cons]
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | rfl | h) <;> simp_all
      · rintro (rfl | rfl | h) <;> simp_all

theorem mem_sortByNat {α : Type _} (f : α → Nat) (x : α) (l : List α) :
    x ∈ sortByNat f l ↔ x ∈ l := by
  induction l with
  | nil => simp [sortByNat]
  | cons a as ih => simp [sortByNat, mem_insertByNat, ih]

theorem length_insertByNat {α : Type _} (f : α → Nat) (x : α) (l : List α) :
    (insertByNat f x l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons a as ih => dsimp only [insertByNat]; split <;> simp [ih]

theorem length_sortByNat {α : Type _} (f : α → Nat) (l : List α) :
    (sortByNat f l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [sortByNat, length_insertByNat, ih]

theorem nodup_insertByNat {α : Type _} (f : α → Nat) {x : α} {l : List α}
    (hx : x ∉ l) (hl : l.Nodup) : (insertByNat f x l).Nodup := by
  induction l with
  | nil => simp [insertByNat]
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    have hne : x ≠ a := fun h => hx (h ▸ List.mem_cons_self)
    have hxs : x ∉ as := fun h => hx (List.mem_cons_of_mem a h)
    dsimp only [insertByNat]
    split
    · exact List.nodup_cons.mpr ⟨hx, List.nodup_cons.mpr hl⟩
    · refine List.nodup_cons.mpr ⟨?_, ih hxs hl.2⟩
      intro hm
      rw [mem_insertByNat] at hm
      rcases hm with rfl | h
      · exact hne rfl
      · exact hl.1 h

theorem nodup_sortByNat {α : Type _} (f : α → Nat) {l : List α} (hl : l.Nodup) :
    (sortByNat f l).Nodup := by
  induction l with
  | nil => exact hl
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    exact nodup_insertByNat f (fun hm => hl.1 ((mem_sortByNat f a as).mp hm)) (ih hl.2)

theorem listSum_insertByNat {α : Type _} (f g : α → Nat) (x : α) (l : List α) :
    listSum (insertByNat f x l) g = g x + listSum l g := by
  induction l with
  | nil => simp [insertByNat, listSum_cons, listSum_nil]
  | cons a as ih =>
    dsimp only [insertByNat]
    split
    · simp [listSum_cons]
    · simp only [listSum_cons, ih]; omega

theorem listSum_sortByNat {α : Type _} (f g : α → Nat) (l : List α) :
    listSum (sortByNat f l) g = listSum l g := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [sortByNat, listSum_cons, listSum_insertByNat, ih]

def IsSortedBy {α : Type _} (f : α → Nat) : List α → Prop
  | [] => True
  | [_] => True
  | x :: y :: xs => f x ≤ f y ∧ IsSortedBy f (y :: xs)

theorem isSortedBy_insert {α : Type _} (f : α → Nat) (x : α) (l : List α)
    (hs : IsSortedBy f l) : IsSortedBy f (insertByNat f x l) := by
  induction l with
  | nil => trivial
  | cons a as ih =>
    dsimp only [insertByNat]
    split
    · exact ⟨‹_›, hs⟩
    · rename_i hlt
      cases as with
      | nil => exact ⟨by omega, trivial⟩
      | cons b bs =>
        dsimp only [insertByNat] at ih ⊢
        by_cases hxb : f x ≤ f b
        · simp only [hxb, ite_true]
          exact ⟨by omega, hxb, hs.2⟩
        · simp only [hxb, ite_false] at ih ⊢
          exact ⟨hs.1, ih hs.2⟩

theorem isSortedBy_sortByNat {α : Type _} (f : α → Nat) (l : List α) :
    IsSortedBy f (sortByNat f l) := by
  induction l with
  | nil => trivial
  | cons a as ih => exact isSortedBy_insert f a (sortByNat f as) ih

theorem isSortedBy_getElem_le {α : Type _} {f : α → Nat} :
    ∀ {l : List α}, IsSortedBy f l → ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length),
      i ≤ j → f (l[i]'hi) ≤ f (l[j]'hj)
  | [], _, i, _, hi, _, _ => absurd hi (Nat.not_lt_zero i)
  | [_], _, i, j, hi, hj, _ => by
    have hi0 : i = 0 := by simp at hi; omega
    have hj0 : j = 0 := by simp at hj; omega
    subst hi0; subst hj0; exact Nat.le_refl _
  | _ :: y :: xs, hs, 0, 0, _, _, _ => Nat.le_refl _
  | _ :: y :: xs, hs, 0, j + 1, _, hj, _ =>
    Nat.le_trans hs.1 (isSortedBy_getElem_le hs.2 (by simp) (by simp at hj; omega) (Nat.zero_le j))
  | _ :: _ :: _, _, i + 1, 0, _, _, hij => absurd hij (by omega)
  | _ :: y :: xs, hs, i + 1, j + 1, hi, hj, hij =>
    isSortedBy_getElem_le hs.2 (by simp at hi; omega) (by simp at hj; omega) (by omega)

end FullResolutionHelpers

section MixedAndOneSidedCuts
variable {n : Nat}

/-- **No Mixed Cut Below `δ(G)`**:
For every cycle-conformal brace with `δ(G) ≥ 4`, NO minimum `k`-cut with `4 ≤ k ≤ δ(G) - 1`
can contain vertices in both parts `A` and `B`. Uses only Lean core axioms. -/
theorem theorem_no_mixed_cut_lt_minDeg (G : BipGraph n) {δ k : Nat}
    (hb : G.IsBrace) (hδ : 4 ≤ δ) (hmin : G.MinDegAtLeast δ) (hconf : G.IsCycleConformal)
    (hκ : G.HasConnectivity k) (hk4 : 4 ≤ k) (hkδ : k + 1 ≤ δ)
    {T : V n → Prop} (hTcut : G.IsVertexCut T) (hTcard : cardV n T = k)
    (hTA : ∃ a, T (.inl a)) (hTB : ∃ b, T (.inr b)) : False := by
  rcases G.exists_componentDecomp (fun _ => True) T with ⟨r, ⟨cd⟩⟩
  have hr2 : 2 ≤ r := ComponentDecomp.two_le_of_cut G cd hTcut
  let i0 : Fin r := ⟨0, by omega⟩
  let i1 : Fin r := ⟨1, by omega⟩
  have hi10 : i1 ≠ i0 := fun h => by have hv := congrArg Fin.val h; dsimp only [i0, i1] at hv; omega
  let C1 : V n → Prop := cd.CompPiece i0
  let C2 : V n → Prop := fun v => ¬ T v ∧ ¬ C1 v
  let D2 : V n → Prop := cd.CompPiece i1
  have hPart : ∀ v, C1 v ∨ C2 v ∨ T v := fun v => by
    by_cases hT : T v
    · exact Or.inr (Or.inr hT)
    · by_cases hC : C1 v
      · exact Or.inl hC
      · exact Or.inr (Or.inl ⟨hT, hC⟩)
  have hDisj12 : ∀ v, ¬ (C1 v ∧ C2 v) := fun _ ⟨h1, _, h2⟩ => h2 h1
  have hDisj1T : ∀ v, ¬ (C1 v ∧ T v) := fun v ⟨h1, hT⟩ => (G.compOf_subset h1).2 hT
  have hDisj2T : ∀ v, ¬ (C2 v ∧ T v) := fun _ ⟨⟨hnT, _⟩, hT⟩ => hnT hT
  have hNoEdge12 : ∀ u v, C1 u → C2 v → ¬ G.adj u v := fun u v hu hv hadj => by
    rcases cd.piece_closed i0 hu trivial hadj with hT | hC1
    · exact hv.1 hT
    · exact hv.2 hC1
  have hC1_conn : G.ConnectedIn C1 := cd.piece_connected i0
  have hD2_conn : G.ConnectedIn D2 := cd.piece_connected i1
  have hD2_C2 : ∀ v, D2 v → C2 v := fun v hv =>
    ⟨(G.compOf_subset hv).2, fun hv1 => hi10 (cd.piece_disjoint hv hv1)⟩
  have hC1_ne : ∃ w, C1 w := cd.piece_nonempty i0
  have hC2_ne : ∃ w, C2 w := ⟨cd.reps i1, hD2_C2 _ (G.compOf_mem_self (cd.mem i1).1 (cd.mem i1).2)⟩
  have hbnd1 := G.closed_piece_bounds_of_minDeg hb hδ hmin (by omega : cardV n T ≤ k) hkδ
    hDisj1T hDisj12 hDisj2T hPart hNoEdge12 hC1_ne hC2_ne
  have hbnd2 := G.closed_piece_bounds_of_minDeg hb hδ hmin (by omega : cardV n T ≤ k) hkδ
    hDisj2T (fun v ⟨h2, h1⟩ => hDisj12 v ⟨h1, h2⟩) hDisj1T
    (fun v => (hPart v).elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim Or.inl (fun h => Or.inr (Or.inr h))))
    (fun u v hu hv hadj => hNoEdge12 v u hv hu (G.adj_symm hadj)) hC2_ne hC1_ne
  have hkC1 : k + 1 ≤ cardV n C1 := by omega
  have hkC2 : k + 1 ≤ cardV n C2 := by omega
  have hmin_touch : ∀ t, T t → ∀ j : Fin r, ∃ u, cd.CompPiece j u ∧ G.adj t u :=
    G.min_cut_touches_every_component hκ cd hTcard hr2
  have hC1_touch : ∀ t, T t → ∀ u, C1 u → ∃ v, C1 v ∧ G.adj t v ∧ G.ReachIn C1 u v := fun t ht _ _ => by
    rcases hmin_touch t ht i0 with ⟨v, hv, hadj⟩
    exact ⟨v, hv, hadj, by exact (hC1_conn.2 _ v ‹_› hv)⟩
  have hC1_touch' : ∀ t, T t → ∀ u, C1 u → ∃ v, C1 v ∧ G.ReachIn C1 u v ∧ G.adj t v := fun t ht u hu => by
    rcases hmin_touch t ht i0 with ⟨v, hv, hadj⟩
    exact ⟨v, hv, hC1_conn.2 u v hu hv, hadj⟩
  have hC2_touch' : ∀ t, T t → ∀ u, C2 u → ∃ v, C2 v ∧ G.ReachIn C2 u v ∧ G.adj t v := fun t ht u hu => by
    rcases cd.cover u ⟨trivial, hu.1⟩ with ⟨j, hj⟩
    have hj0 : j ≠ i0 := fun heq => hu.2 (by rwa [heq] at hj)
    have hj_sub : ∀ z, cd.CompPiece j z → C2 z := fun z hz =>
      ⟨(G.compOf_subset hz).2, fun hz1 => hj0 (cd.piece_disjoint hz hz1)⟩
    rcases hmin_touch t ht j with ⟨v, hv, hadj⟩
    exact ⟨v, hj_sub v hv, G.reachIn_mono hj_sub ((cd.piece_connected j).2 u v hj hv), hadj⟩
  -- Unified gluing helper: extends/connects paths across `C1` and `C2` for chosen `(S1, S2, x, y)`.
  have hglue_wrap : ∀ (S1 S2 : V n → Prop) (x y : V n),
      (∀ v, S1 v → T v) → (∀ v, S2 v → T v) → (∀ v, T v ↔ S1 v ∨ S2 v) →
      x ≠ y → (∀ v, S1 v ∧ S2 v ↔ v = x ∨ v = y) →
      (∃ p1 : List (V n), G.IsSimplePathIn (fun v => C1 v ∨ S1 v) p1 x y ∧ 3 ≤ p1.length ∧ ∀ s, S1 s → s ∈ p1) →
      (∃ p2 : List (V n), G.IsSimplePathIn (fun v => C2 v ∨ S2 v) p2 x y ∧ 3 ≤ p2.length ∧ ∀ s, S2 s → s ∈ p2) →
      (isPartA x ∧ isPartA y →
        cardFin n (fun b => C1 (.inr b)) + cardFin n (fun b => S1 (.inr b)) + 1 =
        cardFin n (fun a => C1 (.inl a)) + cardFin n (fun a => S1 (.inl a))) ∧
      (isPartB x ∧ isPartB y →
        cardFin n (fun a => C1 (.inl a)) + cardFin n (fun a => S1 (.inl a)) + 1 =
        cardFin n (fun b => C1 (.inr b)) + cardFin n (fun b => S1 (.inr b))) ∧
      ((isPartA x ↔ isPartB y) →
        cardFin n (fun a => C1 (.inl a)) + cardFin n (fun a => S1 (.inl a)) =
        cardFin n (fun b => C1 (.inr b)) + cardFin n (fun b => S1 (.inr b))) := by
    intro S1 S2 x y hS1T hS2T hScov hxy hSinter ⟨p1, hp1, hp1_l, hp1_c⟩ ⟨p2, hp2, hp2_l, hp2_c⟩
    exact G.glue_two_side_cycle_balance hconf hPart hDisj12 hDisj1T hDisj2T hNoEdge12
      hS1T hS2T hScov hxy hSinter hp1 hp1_l hp1_c hp2 hp2_l hp2_c
  have hpath_C1 : ∀ (S1 : V n → Prop) (hS1T : ∀ v, S1 v → T v) (x y : V n)
      (hx : S1 x) (hy : S1 y) (hxy : x ≠ y)
      (h3 : 3 ≤ cardV n S1)
      (hdeg1 : ∀ w, S1 w → w ≠ x → w ≠ y →
        cardV n S1 - 1 ≤ cardV n (fun u => C1 u ∧ G.adj w u) + cardV n (fun u => S1 u ∧ G.adj w u)),
      ∃ p1 : List (V n), G.IsSimplePathIn (fun v => C1 v ∨ S1 v) p1 x y ∧ 3 ≤ p1.length ∧ ∀ s, S1 s → s ∈ p1 :=
    fun S1 hS1T x y hx hy hxy h3 hdeg1 =>
      G.universal_k_cut_path_extension hκ hk4 hTcard hDisj1T hDisj12 hDisj2T hPart hNoEdge12
        hC2_ne hkC1 hC1_touch' hS1T hx hy hxy h3 hdeg1
  have hpath_C2 : ∀ (S2 : V n → Prop) (hS2T : ∀ v, S2 v → T v) (x y : V n)
      (hx : S2 x) (hy : S2 y) (hxy : x ≠ y)
      (h3 : 3 ≤ cardV n S2)
      (hdeg2 : ∀ w, S2 w → w ≠ x → w ≠ y →
        cardV n S2 - 1 ≤ cardV n (fun u => C2 u ∧ G.adj w u) + cardV n (fun u => S2 u ∧ G.adj w u)),
      ∃ p2 : List (V n), G.IsSimplePathIn (fun v => C2 v ∨ S2 v) p2 x y ∧ 3 ≤ p2.length ∧ ∀ s, S2 s → s ∈ p2 :=
    fun S2 hS2T x y hx hy hxy h3 hdeg2 =>
      G.universal_k_cut_path_extension hκ hk4 hTcard hDisj2T
        (fun v ⟨h2, h1⟩ => hDisj12 v ⟨h1, h2⟩) hDisj1T
        (fun v => (hPart v).elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim Or.inl (fun h => Or.inr (Or.inr h))))
        (fun u v hu hv hadj => hNoEdge12 v u hv hu (G.adj_symm hadj))
        hC1_ne hkC2 hC2_touch' hS2T hx hy hxy h3 hdeg2
  have hear_C1 : ∀ {x y : V n}, T x → T y → x ≠ y →
      ∃ p1 : List (V n), G.IsSimplePathIn (fun v => C1 v ∨ v = x ∨ v = y) p1 x y ∧
        3 ≤ p1.length ∧ ∀ s, (s = x ∨ s = y) → s ∈ p1 := by
    intro x y hxT hyT hxy
    rcases hmin_touch x hxT i0 with ⟨ux, hux, hadjx⟩
    rcases hmin_touch y hyT i0 with ⟨uy, huy, hadjy⟩
    rcases single_ear_path G C1 hC1_conn hxy (fun h => hDisj1T x ⟨h, hxT⟩) (fun h => hDisj1T y ⟨h, hyT⟩)
      hux huy hadjx (G.adj_symm hadjy) with ⟨p1, hp1, hp1_l, _⟩
    exact ⟨p1, hp1, hp1_l, fun s hs => hs.elim
      (fun h => h ▸ mem_of_firstOpt_eq ((bip_firstOpt_eq p1).symm.trans hp1.2.2.1))
      (fun h => h ▸ mem_of_lastOpt_eq ((bip_lastOpt_eq p1).symm.trans hp1.2.2.2.1))⟩
  have hear_C2 : ∀ {x y : V n}, T x → T y → x ≠ y →
      ∃ p2 : List (V n), G.IsSimplePathIn (fun v => C2 v ∨ v = x ∨ v = y) p2 x y ∧
        3 ≤ p2.length ∧ ∀ s, (s = x ∨ s = y) → s ∈ p2 := by
    intro x y hxT hyT hxy
    rcases hmin_touch x hxT i1 with ⟨ux, hux, hadjx⟩
    rcases hmin_touch y hyT i1 with ⟨uy, huy, hadjy⟩
    rcases single_ear_path G D2 hD2_conn hxy (fun h => (hD2_C2 x h).1 hxT) (fun h => (hD2_C2 y h).1 hyT)
      hux huy hadjx (G.adj_symm hadjy) with ⟨p2, hp2, hp2_l, _⟩
    exact ⟨p2, G.isSimplePathIn_mono (fun v hv => hv.elim (fun h => Or.inl (hD2_C2 v h)) Or.inr) hp2,
      hp2_l, fun s hs => hs.elim
        (fun h => h ▸ mem_of_firstOpt_eq ((bip_firstOpt_eq p2).symm.trans hp2.2.2.1))
        (fun h => h ▸ mem_of_lastOpt_eq ((bip_lastOpt_eq p2).symm.trans hp2.2.2.2.1))⟩
  -- Helper when all vertices of `T` satisfy the `C2` degree bound `d_{C2}(w) + d_T(w) ≥ k - 1`.
  have hcase_all_C2 : (∀ w, T w → k - 1 ≤ cardV n (fun u => C2 u ∧ G.adj w u) + cardV n (fun u => T u ∧ G.adj w u)) →
      False := by
    intro hall2
    rcases hTA with ⟨a0, ha0⟩
    rcases hTB with ⟨b0, hb0⟩
    have hb_opp := (hglue_wrap (fun v => v = .inl a0 ∨ v = .inr b0) T (.inl a0) (.inr b0)
      (fun _ h => h.elim (fun he => he ▸ ha0) (fun he => he ▸ hb0)) (fun _ h => h)
      (fun v => ⟨fun hT => Or.inr hT, fun h => h.elim (fun he => he.elim (fun e => e ▸ ha0) (fun e => e ▸ hb0)) id⟩)
      Sum.inl_ne_inr
      (fun v => ⟨fun h => h.1, fun h => ⟨h, h.elim (fun e => e ▸ ha0) (fun e => e ▸ hb0)⟩⟩)
      (hear_C1 ha0 hb0 Sum.inl_ne_inr)
      (hpath_C2 T (fun _ h => h) (.inl a0) (.inr b0) ha0 hb0 Sum.inl_ne_inr (by omega)
        (fun w hw _ _ => by have := hall2 w hw; omega))).2.2 (by simp [isPartA, isPartB])
    have hS1A : cardFin n (fun a => (Sum.inl a : V n) = .inl a0 ∨ (Sum.inl a : V n) = .inr b0) = 1 := by
      rw [← cardFin_singleton a0]; exact cardFin_congr (fun a => by simp [Sum.inl_ne_inr])
    have hS1B : cardFin n (fun b => (Sum.inr b : V n) = .inl a0 ∨ (Sum.inr b : V n) = .inr b0) = 1 := by
      rw [← cardFin_singleton b0]; exact cardFin_congr (fun b => by simp [Sum.inr_ne_inl])
    rw [hS1A, hS1B] at hb_opp
    have hT_split := cardV_eq_add T
    have h4AB : 4 ≤ cardFin n (fun a => T (.inl a)) + cardFin n (fun b => T (.inr b)) := by omega
    by_cases hA2 : 2 ≤ cardFin n (fun a => T (.inl a))
    · have hTA_V : 2 ≤ cardV n (fun v => isPartA v ∧ T v) := by
        have hc : cardV n (fun v => isPartA v ∧ T v) = cardFin n (fun a => T (.inl a)) := by
          rw [cardV_eq_add]
          have h0 : cardFin n (fun b => isPartA (.inr b) ∧ T (.inr b)) = 0 :=
            cardFin_eq_zero_iff.mpr (fun _ h => h.1)
          rw [h0, Nat.add_zero]; exact cardFin_congr (fun a => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩)
        omega
      rcases two_distinct_of_card_ge_two hTA_V with ⟨x1, x2, ⟨hx1A, hx1T⟩, ⟨hx2A, hx2T⟩, hne⟩
      have hb_same := (hglue_wrap (fun v => v = x1 ∨ v = x2) T x1 x2
        (fun _ h => h.elim (fun e => e ▸ hx1T) (fun e => e ▸ hx2T)) (fun _ h => h)
        (fun v => ⟨fun hT => Or.inr hT, fun h => h.elim (fun e => e.elim (fun r => r ▸ hx1T) (fun r => r ▸ hx2T)) id⟩)
        hne (fun v => ⟨fun h => h.1, fun h => ⟨h, h.elim (fun r => r ▸ hx1T) (fun r => r ▸ hx2T)⟩⟩)
        (hear_C1 hx1T hx2T hne)
        (hpath_C2 T (fun _ h => h) x1 x2 hx1T hx2T hne (by omega)
          (fun w hw _ _ => by have := hall2 w hw; omega))).1 ⟨hx1A, hx2A⟩
      have hs1A : cardFin n (fun a => (Sum.inl a : V n) = x1 ∨ Sum.inl a = x2) = 2 := by
        cases x1 with | inr _ => exact False.elim hx1A | inl a1 =>
        cases x2 with | inr _ => exact False.elim hx2A | inl a2 =>
        have ha12 : a1 ≠ a2 := fun h => hne (congrArg Sum.inl h)
        have hd := cardFin_union_disjoint (P := fun a => a = a1) (Q := fun a => a = a2)
          (fun _ ⟨e1, e2⟩ => ha12 (e1.symm.trans e2))
        rw [cardFin_singleton, cardFin_singleton] at hd
        have h2 : (1 : Nat) + 1 = 2 := rfl
        rw [h2] at hd
        rw [← hd]; exact cardFin_congr (fun a => by simp)
      have hs1B : cardFin n (fun b => (Sum.inr b : V n) = x1 ∨ Sum.inr b = x2) = 0 :=
        cardFin_eq_zero_iff.mpr (fun b h => h.elim (fun e => by cases x1 <;> simp_all [isPartA])
          (fun e => by cases x2 <;> simp_all [isPartA]))
      rw [hs1A, hs1B] at hb_same
      omega
    · have hTB_V : 2 ≤ cardV n (fun v => isPartB v ∧ T v) := by
        have hc : cardV n (fun v => isPartB v ∧ T v) = cardFin n (fun b => T (.inr b)) := by
          rw [cardV_eq_add]
          have h0 : cardFin n (fun a => isPartB (.inl a) ∧ T (.inl a)) = 0 :=
            cardFin_eq_zero_iff.mpr (fun _ h => h.1)
          rw [h0, Nat.zero_add]; exact cardFin_congr (fun b => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩)
        omega
      rcases two_distinct_of_card_ge_two hTB_V with ⟨y1, y2, ⟨hy1B, hy1T⟩, ⟨hy2B, hy2T⟩, hne⟩
      have hb_same := (hglue_wrap (fun v => v = y1 ∨ v = y2) T y1 y2
        (fun _ h => h.elim (fun e => e ▸ hy1T) (fun e => e ▸ hy2T)) (fun _ h => h)
        (fun v => ⟨fun hT => Or.inr hT, fun h => h.elim (fun e => e.elim (fun r => r ▸ hy1T) (fun r => r ▸ hy2T)) id⟩)
        hne (fun v => ⟨fun h => h.1, fun h => ⟨h, h.elim (fun r => r ▸ hy1T) (fun r => r ▸ hy2T)⟩⟩)
        (hear_C1 hy1T hy2T hne)
        (hpath_C2 T (fun _ h => h) y1 y2 hy1T hy2T hne (by omega)
          (fun w hw _ _ => by have := hall2 w hw; omega))).2.1 ⟨hy1B, hy2B⟩
      have hs1B : cardFin n (fun b => (Sum.inr b : V n) = y1 ∨ Sum.inr b = y2) = 2 := by
        cases y1 with | inl _ => exact False.elim hy1B | inr b1 =>
        cases y2 with | inl _ => exact False.elim hy2B | inr b2 =>
        have hb12 : b1 ≠ b2 := fun h => hne (congrArg Sum.inr h)
        have hd := cardFin_union_disjoint (P := fun b => b = b1) (Q := fun b => b = b2)
          (fun _ ⟨e1, e2⟩ => hb12 (e1.symm.trans e2))
        rw [cardFin_singleton, cardFin_singleton] at hd
        have h2 : (1 : Nat) + 1 = 2 := rfl
        rw [h2] at hd
        rw [← hd]; exact cardFin_congr (fun b => by simp)
      have hs1A : cardFin n (fun a => (Sum.inl a : V n) = y1 ∨ Sum.inl a = y2) = 0 :=
        cardFin_eq_zero_iff.mpr (fun a h => h.elim (fun e => by cases y1 <;> simp_all [isPartB])
          (fun e => by cases y2 <;> simp_all [isPartB]))
      rw [hs1A, hs1B] at hb_same
      omega
  -- Symmetric helper when all vertices of `T` satisfy `d_{C1}(w) + d_T(w) ≥ k - 1`.
  have hcase_all_C1 : (∀ w, T w → k - 1 ≤ cardV n (fun u => C1 u ∧ G.adj w u) + cardV n (fun u => T u ∧ G.adj w u)) →
      False := by
    intro hall1
    rcases hTA with ⟨a0, ha0⟩
    rcases hTB with ⟨b0, hb0⟩
    have hb_opp := (hglue_wrap T (fun v => v = .inl a0 ∨ v = .inr b0) (.inl a0) (.inr b0)
      (fun _ h => h) (fun _ h => h.elim (fun he => he ▸ ha0) (fun he => he ▸ hb0))
      (fun v => ⟨fun hT => Or.inl hT, fun h => h.elim id (fun he => he.elim (fun e => e ▸ ha0) (fun e => e ▸ hb0))⟩)
      Sum.inl_ne_inr
      (fun v => ⟨fun h => h.2, fun h => ⟨h.elim (fun e => e ▸ ha0) (fun e => e ▸ hb0), h⟩⟩)
      (hpath_C1 T (fun _ h => h) (.inl a0) (.inr b0) ha0 hb0 Sum.inl_ne_inr (by omega)
        (fun w hw _ _ => by have := hall1 w hw; omega))
      (hear_C2 ha0 hb0 Sum.inl_ne_inr)).2.2 (by simp [isPartA, isPartB])
    have hT_split := cardV_eq_add T
    by_cases hA2 : 2 ≤ cardFin n (fun a => T (.inl a))
    · have hTA_V : 2 ≤ cardV n (fun v => isPartA v ∧ T v) := by
        have hc : cardV n (fun v => isPartA v ∧ T v) = cardFin n (fun a => T (.inl a)) := by
          rw [cardV_eq_add]
          have h0 : cardFin n (fun b => isPartA (.inr b) ∧ T (.inr b)) = 0 :=
            cardFin_eq_zero_iff.mpr (fun _ h => h.1)
          rw [h0, Nat.add_zero]; exact cardFin_congr (fun a => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩)
        omega
      rcases two_distinct_of_card_ge_two hTA_V with ⟨x1, x2, ⟨hx1A, hx1T⟩, ⟨hx2A, hx2T⟩, hne⟩
      have hb_same := (hglue_wrap T (fun v => v = x1 ∨ v = x2) x1 x2
        (fun _ h => h) (fun _ h => h.elim (fun e => e ▸ hx1T) (fun e => e ▸ hx2T))
        (fun v => ⟨fun hT => Or.inl hT, fun h => h.elim id (fun e => e.elim (fun r => r ▸ hx1T) (fun r => r ▸ hx2T))⟩)
        hne (fun v => ⟨fun h => h.2, fun h => ⟨h.elim (fun r => r ▸ hx1T) (fun r => r ▸ hx2T), h⟩⟩)
        (hpath_C1 T (fun _ h => h) x1 x2 hx1T hx2T hne (by omega)
          (fun w hw _ _ => by have := hall1 w hw; omega))
        (hear_C2 hx1T hx2T hne)).1 ⟨hx1A, hx2A⟩
      omega
    · have hTB_V : 2 ≤ cardV n (fun v => isPartB v ∧ T v) := by
        have hc : cardV n (fun v => isPartB v ∧ T v) = cardFin n (fun b => T (.inr b)) := by
          rw [cardV_eq_add]
          have h0 : cardFin n (fun a => isPartB (.inl a) ∧ T (.inl a)) = 0 :=
            cardFin_eq_zero_iff.mpr (fun _ h => h.1)
          rw [h0, Nat.zero_add]; exact cardFin_congr (fun b => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩)
        omega
      rcases two_distinct_of_card_ge_two hTB_V with ⟨y1, y2, ⟨hy1B, hy1T⟩, ⟨hy2B, hy2T⟩, hne⟩
      have hb_same := (hglue_wrap T (fun v => v = y1 ∨ v = y2) y1 y2
        (fun _ h => h) (fun _ h => h.elim (fun e => e ▸ hy1T) (fun e => e ▸ hy2T))
        (fun v => ⟨fun hT => Or.inl hT, fun h => h.elim id (fun e => e.elim (fun r => r ▸ hy1T) (fun r => r ▸ hy2T))⟩)
        hne (fun v => ⟨fun h => h.2, fun h => ⟨h.elim (fun r => r ▸ hy1T) (fun r => r ▸ hy2T), h⟩⟩)
        (hpath_C1 T (fun _ h => h) y1 y2 hy1T hy2T hne (by omega)
          (fun w hw _ _ => by have := hall1 w hw; omega))
        (hear_C2 hy1T hy2T hne)).2.1 ⟨hy1B, hy2B⟩
      omega
  -- Apply Exact Partition Lemma with `bonus = 0` (`k + 1 ≤ δ`).
  rcases G.exact_partition_lemma_gen hmin (by omega : 0 ≤ 1) (by omega : k + 1 + 0 ≤ δ)
    hPart hDisj12 hDisj1T hDisj2T hNoEdge12 hTcard with
    ⟨M1, M2, hM1T, hM2T, hMpart, hMdisj, hM1_deg, hM2_deg⟩
  let m := cardV n M1
  have hm_sum : m + cardV n M2 = k := by
    have hu := cardV_union_disjoint hMdisj
    have hc : cardV n (fun v => M1 v ∨ M2 v) = k := by
      rw [← hTcard]; exact cardV_congr (fun v => (hMpart v).symm)
    omega
  have hm_cases : m = 0 ∨ m = k ∨ m = 1 ∨ m = k - 1 ∨ (2 ≤ m ∧ m ≤ k - 2) := by omega
  rcases hm_cases with hm0 | hmk | hm1 | hmk1 | ⟨hm2, hmk2⟩
  · -- Case m = 0: M2 = T
    apply hcase_all_C2
    intro w hwT
    have hwM2 : M2 w := (hMpart w).mp hwT |>.elim
      (fun hwM1 => False.elim (by have := cardV_pos_iff.mpr ⟨w, hwM1⟩; omega)) id
    have h1 := hM2_deg w hwM2
    have hsub : cardV n (fun u => M2 u ∧ G.adj w u) ≤ cardV n (fun u => T u ∧ G.adj w u) :=
      cardV_mono (fun u ⟨h2, ha⟩ => ⟨hM2T u h2, ha⟩)
    omega
  · -- Case m = k: M1 = T
    apply hcase_all_C1
    intro w hwT
    have hwM1 : M1 w := (hMpart w).mp hwT |>.elim id
      (fun hwM2 => False.elim (by have := cardV_pos_iff.mpr ⟨w, hwM2⟩; omega))
    have h1 := hM1_deg w hwM1
    have hsub : cardV n (fun u => M1 u ∧ G.adj w u) ≤ cardV n (fun u => T u ∧ G.adj w u) :=
      cardV_mono (fun u ⟨h1', ha⟩ => ⟨hM1T u h1', ha⟩)
    omega
  · -- Case m = 1
    rcases unique_of_card_eq_one hm1 with ⟨z1, hz1M1, hz1_uniq⟩
    have hz1T : T z1 := hM1T z1 hz1M1
    by_cases hz1_low : cardV n (fun u => C1 u ∧ G.adj z1 u) ≤ 1
    · apply hcase_all_C2
      intro w hwT
      by_cases hwz : w = z1
      · subst hwz
        have hsum := G.cardV_partition_three hDisj12 hDisj1T hDisj2T hPart w
        have hmin_w := hmin w
        omega
      · have hwM2 : M2 w := (hMpart w).mp hwT |>.elim (fun h => False.elim (hwz (hz1_uniq w h))) id
        have h2 := hM2_deg w hwM2
        have hsub : cardV n (fun u => M2 u ∧ G.adj w u) ≤ cardV n (fun u => T u ∧ G.adj w u) :=
          cardV_mono (fun u ⟨h, ha⟩ => ⟨hM2T u h, ha⟩)
        omega
    · have hz1_d2 : 2 ≤ cardV n (fun u => C1 u ∧ G.adj z1 u) := by omega
      have hM2_ge3 : 3 ≤ cardV n M2 := by omega
      have hglue_m1 : ∀ {x y : V n}, M2 x → M2 y → x ≠ y →
          let S1 : V n → Prop := fun v => v = z1 ∨ v = x ∨ v = y
          (isPartA x ∧ isPartA y →
            cardFin n (fun b => C1 (.inr b)) + cardFin n (fun b => S1 (.inr b)) + 1 =
            cardFin n (fun a => C1 (.inl a)) + cardFin n (fun a => S1 (.inl a))) ∧
          (isPartB x ∧ isPartB y →
            cardFin n (fun a => C1 (.inl a)) + cardFin n (fun a => S1 (.inl a)) + 1 =
            cardFin n (fun b => C1 (.inr b)) + cardFin n (fun b => S1 (.inr b))) ∧
          ((isPartA x ↔ isPartB y) →
            cardFin n (fun a => C1 (.inl a)) + cardFin n (fun a => S1 (.inl a)) =
            cardFin n (fun b => C1 (.inr b)) + cardFin n (fun b => S1 (.inr b))) := by
        intro x y hxM2 hyM2 hxy
        let S1 : V n → Prop := fun v => v = z1 ∨ v = x ∨ v = y
        have hxz : x ≠ z1 := fun e => hMdisj x ⟨e ▸ hz1M1, hxM2⟩
        have hyz : y ≠ z1 := fun e => hMdisj y ⟨e ▸ hz1M1, hyM2⟩
        have hS1_3 : cardV n S1 = 3 := by
          have hu1 := cardV_union_disjoint (P := fun v => v = z1) (Q := fun v => v = x ∨ v = y)
            (by rintro v ⟨rfl, rfl | rfl⟩; exact hxz rfl; exact hyz rfl)
          have hu2 := cardV_union_disjoint (P := fun v => v = x) (Q := fun v => v = y)
            (fun _ ⟨e1, e2⟩ => hxy (e1.symm.trans e2))
          rw [cardV_singleton] at hu1
          rw [cardV_singleton, cardV_singleton] at hu2
          dsimp only [S1]; omega
        have hp1 := hpath_C1 S1 (fun _ h => h.elim (fun e => e ▸ hz1T) (fun h => h.elim (fun e => e ▸ hM2T x hxM2) (fun e => e ▸ hM2T y hyM2)))
          x y (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hxy (by omega)
          (fun w hw hwx hwy => by
            have hwz : w = z1 := by
              rcases hw with rfl | rfl | rfl
              · rfl
              · exact False.elim (hwx rfl)
              · exact False.elim (hwy rfl)
            rw [hwz]; omega)
        have hp2 := hpath_C2 M2 hM2T x y hxM2 hyM2 hxy hM2_ge3 (fun w hw _ _ => by have := hM2_deg w hw; omega)
        refine hglue_wrap S1 M2 x y
          (fun _ h => h.elim (fun e => e ▸ hz1T) (fun h => h.elim (fun e => e ▸ hM2T x hxM2) (fun e => e ▸ hM2T y hyM2)))
          hM2T
          (fun v => ⟨fun hT => (hMpart v).mp hT |>.elim (fun h1 => Or.inl (Or.inl (hz1_uniq v h1))) Or.inr,
            fun h => h.elim (fun hs => hs.elim (fun e => e ▸ hz1T) (fun e => e.elim (fun r => r ▸ hM2T x hxM2) (fun r => r ▸ hM2T y hyM2))) (hM2T v)⟩)
          hxy
          (fun v => ⟨by rintro ⟨h1 | h2 | h3, hv2⟩; exact False.elim (hMdisj v ⟨h1 ▸ hz1M1, hv2⟩); exact Or.inl h2; exact Or.inr h3,
            by rintro (rfl | rfl); exact ⟨Or.inr (Or.inl rfl), hxM2⟩; exact ⟨Or.inr (Or.inr rfl), hyM2⟩⟩)
          hp1 hp2
      have hS1_count : ∀ {x y : V n}, x ≠ z1 → y ≠ z1 → x ≠ y →
          let S1 : V n → Prop := fun v => v = z1 ∨ v = x ∨ v = y
          cardFin n (fun a => S1 (.inl a)) = (if isPartA z1 then 1 else 0) + (if isPartA x then 1 else 0) + (if isPartA y then 1 else 0) ∧
          cardFin n (fun b => S1 (.inr b)) = (if isPartB z1 then 1 else 0) + (if isPartB x then 1 else 0) + (if isPartB y then 1 else 0) := by
        intro x y hxz hyz hxy S1
        have hspA : ∀ (P Q : Fin n → Prop), (∀ a, ¬ (P a ∧ Q a)) →
            cardFin n (fun a => P a ∨ Q a) = cardFin n P + cardFin n Q := fun P Q h => cardFin_union_disjoint h
        have hcA1 := hspA (fun a => Sum.inl a = z1) (fun a => Sum.inl a = x ∨ Sum.inl a = y)
          (by rintro a ⟨h1, h2 | h2⟩; exact hxz (h2.symm.trans h1); exact hyz (h2.symm.trans h1))
        have hcA2 := hspA (fun a => Sum.inl a = x) (fun a => Sum.inl a = y)
          (fun a ⟨h1, h2⟩ => hxy (h1.symm.trans h2))
        have hcB1 := hspA (fun b => Sum.inr b = z1) (fun b => Sum.inr b = x ∨ Sum.inr b = y)
          (by rintro b ⟨h1, h2 | h2⟩; exact hxz (h2.symm.trans h1); exact hyz (h2.symm.trans h1))
        have hcB2 := hspA (fun b => Sum.inr b = x) (fun b => Sum.inr b = y)
          (fun b ⟨h1, h2⟩ => hxy (h1.symm.trans h2))
        rw [cardFin_ite_partA] at hcA1
        rw [cardFin_ite_partA, cardFin_ite_partA] at hcA2
        rw [cardFin_ite_partB] at hcB1
        rw [cardFin_ite_partB, cardFin_ite_partB] at hcB2
        dsimp only [S1]; omega
      by_cases hM2_mix : (∃ a, M2 (.inl a)) ∧ (∃ b, M2 (.inr b))
      · rcases hM2_mix with ⟨⟨a0, ha0⟩, ⟨b0, hb0⟩⟩
        have hb0_opp := (hglue_m1 ha0 hb0 Sum.inl_ne_inr).2.2 (by simp [isPartA, isPartB])
        have hsc0 := hS1_count (fun e => hMdisj _ ⟨e ▸ hz1M1, ha0⟩) (fun e => hMdisj _ ⟨e ▸ hz1M1, hb0⟩) Sum.inl_ne_inr
        have hAB_M2 := cardV_eq_add M2
        have hAa0 : isPartA (Sum.inl a0 : V n) = True := rfl
        have hBa0 : isPartB (Sum.inl a0 : V n) = False := rfl
        have hAb0 : isPartA (Sum.inr b0 : V n) = False := rfl
        have hBb0 : isPartB (Sum.inr b0 : V n) = True := rfl
        dsimp only at hb0_opp hsc0
        rw [hAa0, hBa0, hAb0, hBb0] at hsc0
        simp only [ite_true, ite_false] at hsc0
        rw [hsc0.1, hsc0.2] at hb0_opp
        by_cases hM2A : 2 ≤ cardFin n (fun a => M2 (.inl a))
        · have hV : 2 ≤ cardV n (fun v => isPartA v ∧ M2 v) := by
            have hc : cardV n (fun v => isPartA v ∧ M2 v) = cardFin n (fun a => M2 (.inl a)) := by
              have h0 : cardFin n (fun b => isPartA (.inr b) ∧ M2 (.inr b)) = 0 :=
                cardFin_eq_zero_iff.mpr (fun _ h => h.1)
              rw [cardV_eq_add, h0, Nat.add_zero]
              exact cardFin_congr (fun a => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩)
            omega
          rcases two_distinct_of_card_ge_two hV with ⟨x1, x2, ⟨hx1A, hx1M⟩, ⟨hx2A, hx2M⟩, hne⟩
          have hb_s := (hglue_m1 hx1M hx2M hne).1 ⟨hx1A, hx2A⟩
          have hsc := hS1_count (fun e => hMdisj _ ⟨e ▸ hz1M1, hx1M⟩) (fun e => hMdisj _ ⟨e ▸ hz1M1, hx2M⟩) hne
          have hA1 : isPartA x1 = True := eq_true hx1A
          have hA2 : isPartA x2 = True := eq_true hx2A
          have hB1 : isPartB x1 = False := eq_false (fun h => by cases x1 with | inl _ => exact h | inr _ => exact hx1A)
          have hB2 : isPartB x2 = False := eq_false (fun h => by cases x2 with | inl _ => exact h | inr _ => exact hx2A)
          dsimp only at hb_s hsc
          rw [hA1, hA2, hB1, hB2] at hsc
          simp only [ite_true, ite_false] at hsc
          rw [hsc.1, hsc.2] at hb_s
          omega
        · have hV : 2 ≤ cardV n (fun v => isPartB v ∧ M2 v) := by
            have hc : cardV n (fun v => isPartB v ∧ M2 v) = cardFin n (fun b => M2 (.inr b)) := by
              have h0 : cardFin n (fun a => isPartB (.inl a) ∧ M2 (.inl a)) = 0 :=
                cardFin_eq_zero_iff.mpr (fun _ h => h.1)
              rw [cardV_eq_add, h0, Nat.zero_add]
              exact cardFin_congr (fun b => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩)
            omega
          rcases two_distinct_of_card_ge_two hV with ⟨y1, y2, ⟨hy1B, hy1M⟩, ⟨hy2B, hy2M⟩, hne⟩
          have hb_s := (hglue_m1 hy1M hy2M hne).2.1 ⟨hy1B, hy2B⟩
          have hsc := hS1_count (fun e => hMdisj _ ⟨e ▸ hz1M1, hy1M⟩) (fun e => hMdisj _ ⟨e ▸ hz1M1, hy2M⟩) hne
          have hB1 : isPartB y1 = True := eq_true hy1B
          have hB2 : isPartB y2 = True := eq_true hy2B
          have hA1 : isPartA y1 = False := eq_false (fun h => by cases y1 with | inl _ => exact hy1B | inr _ => exact h)
          have hA2 : isPartA y2 = False := eq_false (fun h => by cases y2 with | inl _ => exact hy2B | inr _ => exact h)
          dsimp only at hb_s hsc
          rw [hA1, hA2, hB1, hB2] at hsc
          simp only [ite_true, ite_false] at hsc
          rw [hsc.1, hsc.2] at hb_s
          omega
      · by_cases hM2_A : ∃ a, M2 (.inl a)
        · have hM2_B0 : ∀ b, ¬ M2 (.inr b) := fun b hb => hM2_mix ⟨hM2_A, b, hb⟩
          rcases hTB with ⟨bz, hbz⟩
          have hbz1 : .inr bz = z1 := hz1_uniq _ ((hMpart (.inr bz)).mp hbz |>.elim id (fun h => False.elim (hM2_B0 bz h)))
          have hTB1 : cardFin n (fun b => T (.inr b)) = 1 := by
            rw [← cardFin_singleton bz]
            exact cardFin_congr (fun b => ⟨fun hb => by
              have hb1 := (hMpart (.inr b)).mp hb |>.elim id (fun h => False.elim (hM2_B0 b h))
              exact Sum.inr.inj (hz1_uniq _ hb1 |>.trans hbz1.symm), fun h => h ▸ hbz⟩)
          rcases two_distinct_of_card_ge_two (by omega : 2 ≤ cardV n M2) with ⟨x, y, hxM2, hyM2, hxy⟩
          have hxA : isPartA x := by cases hxx : x with | inl _ => trivial | inr b => exact False.elim (hM2_B0 b (hxx ▸ hxM2))
          have hyA : isPartA y := by cases hyy : y with | inl _ => trivial | inr b => exact False.elim (hM2_B0 b (hyy ▸ hyM2))
          have hb_s := (hglue_m1 hxM2 hyM2 hxy).1 ⟨hxA, hyA⟩
          have hsc := hS1_count (fun e => hMdisj _ ⟨e ▸ hz1M1, hxM2⟩) (fun e => hMdisj _ ⟨e ▸ hz1M1, hyM2⟩) hxy
          have hAz : isPartA z1 = False := eq_false (by rw [← hbz1]; exact id)
          have hBz : isPartB z1 = True := eq_true (by rw [← hbz1]; trivial)
          have hAx : isPartA x = True := eq_true hxA
          have hAy : isPartA y = True := eq_true hyA
          have hBx : isPartB x = False := eq_false (fun h => by cases x with | inl _ => exact h | inr _ => exact hxA)
          have hBy : isPartB y = False := eq_false (fun h => by cases y with | inl _ => exact h | inr _ => exact hyA)
          dsimp only at hb_s hsc
          rw [hAz, hBz, hAx, hAy, hBx, hBy] at hsc
          simp only [ite_true, ite_false] at hsc
          rw [hsc.1, hsc.2] at hb_s
          omega
        · have hM2_A0 : ∀ a, ¬ M2 (.inl a) := fun a ha => hM2_A ⟨a, ha⟩
          rcases hTA with ⟨az, haz⟩
          have haz1 : .inl az = z1 := hz1_uniq _ ((hMpart (.inl az)).mp haz |>.elim id (fun h => False.elim (hM2_A0 az h)))
          have hTA1 : cardFin n (fun a => T (.inl a)) = 1 := by
            rw [← cardFin_singleton az]
            exact cardFin_congr (fun a => ⟨fun ha => by
              have ha1 := (hMpart (.inl a)).mp ha |>.elim id (fun h => False.elim (hM2_A0 a h))
              exact Sum.inl.inj (hz1_uniq _ ha1 |>.trans haz1.symm), fun h => h ▸ haz⟩)
          rcases two_distinct_of_card_ge_two (by omega : 2 ≤ cardV n M2) with ⟨x, y, hxM2, hyM2, hxy⟩
          have hxB : isPartB x := by cases hxx : x with | inr _ => trivial | inl a => exact False.elim (hM2_A0 a (hxx ▸ hxM2))
          have hyB : isPartB y := by cases hyy : y with | inr _ => trivial | inl a => exact False.elim (hM2_A0 a (hyy ▸ hyM2))
          have hb_s := (hglue_m1 hxM2 hyM2 hxy).2.1 ⟨hxB, hyB⟩
          have hsc := hS1_count (fun e => hMdisj _ ⟨e ▸ hz1M1, hxM2⟩) (fun e => hMdisj _ ⟨e ▸ hz1M1, hyM2⟩) hxy
          have hAz : isPartA z1 = True := eq_true (by rw [← haz1]; trivial)
          have hBz : isPartB z1 = False := eq_false (by rw [← haz1]; exact id)
          have hBx : isPartB x = True := eq_true hxB
          have hBy : isPartB y = True := eq_true hyB
          have hAx : isPartA x = False := eq_false (fun h => by cases x with | inl _ => exact hxB | inr _ => exact h)
          have hAy : isPartA y = False := eq_false (fun h => by cases y with | inl _ => exact hyB | inr _ => exact h)
          dsimp only at hb_s hsc
          rw [hAz, hBz, hAx, hAy, hBx, hBy] at hsc
          simp only [ite_true, ite_false] at hsc
          rw [hsc.1, hsc.2] at hb_s
          omega
  · -- Case m = k - 1 (i.e. |M2| = 1)
    have hM2_1 : cardV n M2 = 1 := by omega
    rcases unique_of_card_eq_one hM2_1 with ⟨z2, hz2M2, hz2_uniq⟩
    have hz2T : T z2 := hM2T z2 hz2M2
    by_cases hz2_low : cardV n (fun u => C2 u ∧ G.adj z2 u) ≤ 1
    · apply hcase_all_C1
      intro w hwT
      by_cases hwz : w = z2
      · subst hwz
        have hsum := G.cardV_partition_three hDisj12 hDisj1T hDisj2T hPart w
        have hmin_w := hmin w
        omega
      · have hwM1 : M1 w := (hMpart w).mp hwT |>.elim id (fun h => False.elim (hwz (hz2_uniq w h)))
        have h1 := hM1_deg w hwM1
        have hsub : cardV n (fun u => M1 u ∧ G.adj w u) ≤ cardV n (fun u => T u ∧ G.adj w u) :=
          cardV_mono (fun u ⟨h, ha⟩ => ⟨hM1T u h, ha⟩)
        omega
    · have hz2_d2 : 2 ≤ cardV n (fun u => C2 u ∧ G.adj z2 u) := by omega
      have hM1_ge3 : 3 ≤ cardV n M1 := by omega
      have hglue_mk1 : ∀ {x y : V n}, M1 x → M1 y → x ≠ y →
          (isPartA x ∧ isPartA y →
            cardFin n (fun b => C1 (.inr b)) + cardFin n (fun b => M1 (.inr b)) + 1 =
            cardFin n (fun a => C1 (.inl a)) + cardFin n (fun a => M1 (.inl a))) ∧
          (isPartB x ∧ isPartB y →
            cardFin n (fun a => C1 (.inl a)) + cardFin n (fun a => M1 (.inl a)) + 1 =
            cardFin n (fun b => C1 (.inr b)) + cardFin n (fun b => M1 (.inr b))) ∧
          ((isPartA x ↔ isPartB y) →
            cardFin n (fun a => C1 (.inl a)) + cardFin n (fun a => M1 (.inl a)) =
            cardFin n (fun b => C1 (.inr b)) + cardFin n (fun b => M1 (.inr b))) := by
        intro x y hxM1 hyM1 hxy
        let S2 : V n → Prop := fun v => v = z2 ∨ v = x ∨ v = y
        have hxz : x ≠ z2 := fun e => hMdisj x ⟨hxM1, e ▸ hz2M2⟩
        have hyz : y ≠ z2 := fun e => hMdisj y ⟨hyM1, e ▸ hz2M2⟩
        have hS2_3 : cardV n S2 = 3 := by
          have hu1 := cardV_union_disjoint (P := fun v => v = z2) (Q := fun v => v = x ∨ v = y)
            (by rintro v ⟨rfl, rfl | rfl⟩; exact hxz rfl; exact hyz rfl)
          have hu2 := cardV_union_disjoint (P := fun v => v = x) (Q := fun v => v = y)
            (fun _ ⟨e1, e2⟩ => hxy (e1.symm.trans e2))
          rw [cardV_singleton] at hu1
          rw [cardV_singleton, cardV_singleton] at hu2
          dsimp only [S2]; omega
        have hp1 := hpath_C1 M1 hM1T x y hxM1 hyM1 hxy hM1_ge3 (fun w hw _ _ => by have := hM1_deg w hw; omega)
        have hp2 := hpath_C2 S2 (fun _ h => h.elim (fun e => e ▸ hz2T) (fun h => h.elim (fun e => e ▸ hM1T x hxM1) (fun e => e ▸ hM1T y hyM1)))
          x y (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hxy (by omega)
          (fun w hw hwx hwy => by
            have hwz : w = z2 := by
              rcases hw with rfl | rfl | rfl
              · rfl
              · exact False.elim (hwx rfl)
              · exact False.elim (hwy rfl)
            rw [hwz]; omega)
        refine hglue_wrap M1 S2 x y hM1T
          (fun _ h => h.elim (fun e => e ▸ hz2T) (fun h => h.elim (fun e => e ▸ hM1T x hxM1) (fun e => e ▸ hM1T y hyM1)))
          (fun v => ⟨fun hT => (hMpart v).mp hT |>.elim Or.inl (fun h2 => Or.inr (Or.inl (hz2_uniq v h2))),
            fun h => h.elim (hM1T v) (fun hs => hs.elim (fun e => e ▸ hz2T) (fun e => e.elim (fun r => r ▸ hM1T x hxM1) (fun r => r ▸ hM1T y hyM1)))⟩)
          hxy
          (fun v => ⟨by rintro ⟨hv1, h1 | h2 | h3⟩; exact False.elim (hMdisj v ⟨hv1, h1 ▸ hz2M2⟩); exact Or.inl h2; exact Or.inr h3,
            by rintro (rfl | rfl); exact ⟨hxM1, Or.inr (Or.inl rfl)⟩; exact ⟨hyM1, Or.inr (Or.inr rfl)⟩⟩)
          hp1 hp2
      by_cases hM1_mix : (∃ a, M1 (.inl a)) ∧ (∃ b, M1 (.inr b))
      · rcases hM1_mix with ⟨⟨a0, ha0⟩, ⟨b0, hb0⟩⟩
        have hb0_opp := (hglue_mk1 ha0 hb0 Sum.inl_ne_inr).2.2 (by simp [isPartA, isPartB])
        have hAB_M1 := cardV_eq_add M1
        by_cases hM1A : 2 ≤ cardFin n (fun a => M1 (.inl a))
        · have hV : 2 ≤ cardV n (fun v => isPartA v ∧ M1 v) := by
            have hc : cardV n (fun v => isPartA v ∧ M1 v) = cardFin n (fun a => M1 (.inl a)) := by
              have h0 : cardFin n (fun b => isPartA (.inr b) ∧ M1 (.inr b)) = 0 :=
                cardFin_eq_zero_iff.mpr (fun _ h => h.1)
              rw [cardV_eq_add, h0, Nat.add_zero]
              exact cardFin_congr (fun a => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩)
            omega
          rcases two_distinct_of_card_ge_two hV with ⟨x1, x2, ⟨hx1A, hx1M⟩, ⟨hx2A, hx2M⟩, hne⟩
          have hb_s := (hglue_mk1 hx1M hx2M hne).1 ⟨hx1A, hx2A⟩
          omega
        · have hV : 2 ≤ cardV n (fun v => isPartB v ∧ M1 v) := by
            have hc : cardV n (fun v => isPartB v ∧ M1 v) = cardFin n (fun b => M1 (.inr b)) := by
              have h0 : cardFin n (fun a => isPartB (.inl a) ∧ M1 (.inl a)) = 0 :=
                cardFin_eq_zero_iff.mpr (fun _ h => h.1)
              rw [cardV_eq_add, h0, Nat.zero_add]
              exact cardFin_congr (fun b => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩)
            omega
          rcases two_distinct_of_card_ge_two hV with ⟨y1, y2, ⟨hy1B, hy1M⟩, ⟨hy2B, hy2M⟩, hne⟩
          have hb_s := (hglue_mk1 hy1M hy2M hne).2.1 ⟨hy1B, hy2B⟩
          omega
      · by_cases hM1_A : ∃ a, M1 (.inl a)
        · have hM1_B0 : ∀ b, ¬ M1 (.inr b) := fun b hb => hM1_mix ⟨hM1_A, b, hb⟩
          rcases hTB with ⟨bz, hbz⟩
          have hbz2 : .inr bz = z2 := hz2_uniq _ ((hMpart (.inr bz)).mp hbz |>.elim (fun h => False.elim (hM1_B0 bz h)) id)
          have hTA_eq : cardFin n (fun a => M1 (.inl a)) = cardFin n (fun a => T (.inl a)) :=
            cardFin_congr (fun a => ⟨hM1T (.inl a), fun ha => (hMpart (.inl a)).mp ha |>.elim id
              (fun h2 => False.elim (Sum.inl_ne_inr ((hz2_uniq (.inl a) h2).trans hbz2.symm)))⟩)
          have hMB0 : cardFin n (fun b => M1 (.inr b)) = 0 := cardFin_eq_zero_iff.mpr hM1_B0
          rcases two_distinct_of_card_ge_two (by omega : 2 ≤ cardV n M1) with ⟨x, y, hxM1, hyM1, hxy⟩
          have hxA : isPartA x := by cases hxx : x with | inl _ => trivial | inr b => exact False.elim (hM1_B0 b (hxx ▸ hxM1))
          have hyA : isPartA y := by cases hyy : y with | inl _ => trivial | inr b => exact False.elim (hM1_B0 b (hyy ▸ hyM1))
          have hb_s := (hglue_mk1 hxM1 hyM1 hxy).1 ⟨hxA, hyA⟩
          omega
        · have hM1_A0 : ∀ a, ¬ M1 (.inl a) := fun a ha => hM1_A ⟨a, ha⟩
          rcases hTA with ⟨az, haz⟩
          have haz2 : .inl az = z2 := hz2_uniq _ ((hMpart (.inl az)).mp haz |>.elim (fun h => False.elim (hM1_A0 az h)) id)
          have hTB_eq : cardFin n (fun b => M1 (.inr b)) = cardFin n (fun b => T (.inr b)) :=
            cardFin_congr (fun b => ⟨hM1T (.inr b), fun hb => (hMpart (.inr b)).mp hb |>.elim id
              (fun h2 => False.elim (Sum.inr_ne_inl ((hz2_uniq (.inr b) h2).trans haz2.symm)))⟩)
          have hMA0 : cardFin n (fun a => M1 (.inl a)) = 0 := cardFin_eq_zero_iff.mpr hM1_A0
          rcases two_distinct_of_card_ge_two (by omega : 2 ≤ cardV n M1) with ⟨x, y, hxM1, hyM1, hxy⟩
          have hxB : isPartB x := by cases hxx : x with | inr _ => trivial | inl a => exact False.elim (hM1_A0 a (hxx ▸ hxM1))
          have hyB : isPartB y := by cases hyy : y with | inr _ => trivial | inl a => exact False.elim (hM1_A0 a (hyy ▸ hyM1))
          have hb_s := (hglue_mk1 hxM1 hyM1 hxy).2.1 ⟨hxB, hyB⟩
          omega
  · -- Case 2 ≤ m ≤ k - 2
    have hglue_mid : ∀ {x y : V n}, M1 x → M2 y →
        let S1 : V n → Prop := fun v => M1 v ∨ v = y
        (isPartA x ∧ isPartA y →
          cardFin n (fun b => C1 (.inr b)) + cardFin n (fun b => S1 (.inr b)) + 1 =
          cardFin n (fun a => C1 (.inl a)) + cardFin n (fun a => S1 (.inl a))) ∧
        (isPartB x ∧ isPartB y →
          cardFin n (fun a => C1 (.inl a)) + cardFin n (fun a => S1 (.inl a)) + 1 =
          cardFin n (fun b => C1 (.inr b)) + cardFin n (fun b => S1 (.inr b))) ∧
        ((isPartA x ↔ isPartB y) →
          cardFin n (fun a => C1 (.inl a)) + cardFin n (fun a => S1 (.inl a)) =
          cardFin n (fun b => C1 (.inr b)) + cardFin n (fun b => S1 (.inr b))) := by
      intro x y hxM1 hyM2
      have hxy : x ≠ y := fun e => hMdisj x ⟨hxM1, e ▸ hyM2⟩
      let S1 : V n → Prop := fun v => M1 v ∨ v = y
      let S2 : V n → Prop := fun v => M2 v ∨ v = x
      have hS1_card : cardV n S1 = m + 1 := by
        have hu := cardV_union_disjoint (P := M1) (Q := fun v => v = y)
          (fun _ ⟨h1, e⟩ => hMdisj y ⟨e ▸ h1, hyM2⟩)
        rw [cardV_singleton] at hu; dsimp only [S1, m]; omega
      have hS2_card : cardV n S2 = (k - m) + 1 := by
        have hu := cardV_union_disjoint (P := M2) (Q := fun v => v = x)
          (fun _ ⟨h2, e⟩ => hMdisj x ⟨hxM1, e ▸ h2⟩)
        rw [cardV_singleton] at hu; dsimp only [S2]; omega
      have hp1 := hpath_C1 S1 (fun _ h => h.elim (hM1T _) (fun e => e ▸ hM2T y hyM2))
        x y (Or.inl hxM1) (Or.inr rfl) hxy (by omega)
        (fun w hw hwx hwy => by
          have hwM1 : M1 w := hw.elim id (fun e => False.elim (hwy e))
          have hd1 := hM1_deg w hwM1
          have hsub : cardV n (fun u => M1 u ∧ G.adj w u) ≤ cardV n (fun u => S1 u ∧ G.adj w u) :=
            cardV_mono (fun u ⟨h, ha⟩ => ⟨Or.inl h, ha⟩)
          omega)
      have hp2 := hpath_C2 S2 (fun _ h => h.elim (hM2T _) (fun e => e ▸ hM1T x hxM1))
        x y (Or.inr rfl) (Or.inl hyM2) hxy (by omega)
        (fun w hw hwx hwy => by
          have hwM2 : M2 w := hw.elim id (fun e => False.elim (hwx e))
          have hd2 := hM2_deg w hwM2
          have hsub : cardV n (fun u => M2 u ∧ G.adj w u) ≤ cardV n (fun u => S2 u ∧ G.adj w u) :=
            cardV_mono (fun u ⟨h, ha⟩ => ⟨Or.inl h, ha⟩)
          omega)
      refine hglue_wrap S1 S2 x y
        (fun _ h => h.elim (hM1T _) (fun e => e ▸ hM2T y hyM2))
        (fun _ h => h.elim (hM2T _) (fun e => e ▸ hM1T x hxM1))
        (fun v => ⟨fun hT => (hMpart v).mp hT |>.elim (fun h1 => Or.inl (Or.inl h1)) (fun h2 => Or.inr (Or.inl h2)),
          fun h => h.elim (fun hs => hs.elim (hM1T v) (fun e => e ▸ hM2T y hyM2))
            (fun hs => hs.elim (hM2T v) (fun e => e ▸ hM1T x hxM1))⟩)
        hxy
        (fun v => ⟨by rintro ⟨h1 | rfl, h2 | rfl⟩; exact False.elim (hMdisj v ⟨h1, h2⟩); exact Or.inl rfl; exact Or.inr rfl; exact Or.inr rfl,
          by rintro (rfl | rfl); exact ⟨Or.inl hxM1, Or.inr rfl⟩; exact ⟨Or.inr rfl, Or.inl hyM2⟩⟩)
        hp1 hp2
    have hS1_mid_card : ∀ {y : V n}, M2 y →
        let S1 : V n → Prop := fun v => M1 v ∨ v = y
        cardFin n (fun a => S1 (.inl a)) = cardFin n (fun a => M1 (.inl a)) + (if isPartA y then 1 else 0) ∧
        cardFin n (fun b => S1 (.inr b)) = cardFin n (fun b => M1 (.inr b)) + (if isPartB y then 1 else 0) := by
      intro y hyM2 S1
      have hcA := cardFin_union_disjoint (P := fun a => M1 (.inl a)) (Q := fun a => Sum.inl a = y)
        (fun a ⟨h1, hy⟩ => hMdisj y ⟨hy ▸ h1, hyM2⟩)
      have hcB := cardFin_union_disjoint (P := fun b => M1 (.inr b)) (Q := fun b => Sum.inr b = y)
        (fun b ⟨h1, hy⟩ => hMdisj y ⟨hy ▸ h1, hyM2⟩)
      rw [cardFin_ite_partA] at hcA
      rw [cardFin_ite_partB] at hcB
      exact ⟨hcA, hcB⟩
    by_cases hM1_mix : (∃ a, M1 (.inl a)) ∧ (∃ b, M1 (.inr b))
    · rcases hM1_mix with ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩⟩
      rcases cardV_pos_iff.mp (by omega : 0 < cardV n M2) with ⟨y, hyM2⟩
      have h1 := hglue_mid ha1 hyM2
      have h2 := hglue_mid hb1 hyM2
      cases hy : y with
      | inl ay =>
        have hA := h1.1 ⟨trivial, by simp [hy, isPartA]⟩
        have hO := h2.2.2 (by simp [hy, isPartA, isPartB])
        dsimp only at hA hO
        omega
      | inr by_ =>
        have hO := h1.2.2 (by simp [hy, isPartA, isPartB])
        have hB := h2.2.1 ⟨trivial, by simp [hy, isPartB]⟩
        dsimp only at hO hB
        omega
    · have hA_inl : ∀ a : Fin n, (if isPartA (Sum.inl a : V n) then (1 : Nat) else 0) = 1 :=
        fun a => by split; rfl; next h => exact False.elim (h trivial)
      have hA_inr : ∀ b : Fin n, (if isPartA (Sum.inr b : V n) then (1 : Nat) else 0) = 0 :=
        fun b => by split; (next h => exact False.elim h); rfl
      have hB_inl : ∀ a : Fin n, (if isPartB (Sum.inl a : V n) then (1 : Nat) else 0) = 0 :=
        fun a => by split; (next h => exact False.elim h); rfl
      have hB_inr : ∀ b : Fin n, (if isPartB (Sum.inr b : V n) then (1 : Nat) else 0) = 1 :=
        fun b => by split; rfl; next h => exact False.elim (h trivial)
      by_cases hM2_mix : (∃ a, M2 (.inl a)) ∧ (∃ b, M2 (.inr b))
      · rcases hM2_mix with ⟨⟨a2, ha2⟩, ⟨b2, hb2⟩⟩
        rcases cardV_pos_iff.mp (by omega : 0 < cardV n M1) with ⟨x, hxM1⟩
        have h1 := hglue_mid hxM1 ha2
        have h2 := hglue_mid hxM1 hb2
        have hs1 := hS1_mid_card ha2
        have hs2 := hS1_mid_card hb2
        dsimp only at hs1 hs2 h1 h2
        rw [hA_inl a2, hB_inl a2] at hs1
        rw [hA_inr b2, hB_inr b2] at hs2
        rw [hs1.1, hs1.2] at h1
        rw [hs2.1, hs2.2] at h2
        cases hx : x with
        | inl ax =>
          have hA := h1.1 ⟨by simp [hx, isPartA], trivial⟩
          have hO := h2.2.2 (by simp [hx, isPartA, isPartB])
          omega
        | inr bx =>
          have hO := h1.2.2 (by simp [hx, isPartA, isPartB])
          have hB := h2.2.1 ⟨by simp [hx, isPartB], trivial⟩
          omega
      · by_cases hM1_A : ∃ a, M1 (.inl a)
        · have hM1_B0 : ∀ b, ¬ M1 (.inr b) := fun b hb => hM1_mix ⟨hM1_A, b, hb⟩
          have hM2_A0 : ∀ a, ¬ M2 (.inl a) := fun a ha => by
            rcases hTB with ⟨b0, hb0⟩
            have hb0_2 : M2 (.inr b0) := (hMpart (.inr b0)).mp hb0 |>.elim (fun h1 => False.elim (hM1_B0 b0 h1)) id
            exact hM2_mix ⟨⟨a, ha⟩, ⟨b0, hb0_2⟩⟩
          rcases hM1_A with ⟨a1, ha1⟩
          rcases hTB with ⟨b2, hb2⟩
          have hb2_M : M2 (.inr b2) := (hMpart (.inr b2)).mp hb2 |>.elim (fun h1 => False.elim (hM1_B0 b2 h1)) id
          have hO := (hglue_mid ha1 hb2_M).2.2 (by simp [isPartA, isPartB])
          have hs := hS1_mid_card hb2_M
          dsimp only at hO hs
          rw [hA_inr b2, hB_inr b2] at hs
          rw [hs.1, hs.2] at hO
          have hMA_eq : cardFin n (fun a => M1 (.inl a)) = cardFin n (fun a => T (.inl a)) :=
            cardFin_congr (fun a => ⟨hM1T (.inl a), fun ha => (hMpart (.inl a)).mp ha |>.elim id (fun h2 => False.elim (hM2_A0 a h2))⟩)
          have hMB0 : cardFin n (fun b => M1 (.inr b)) = 0 := cardFin_eq_zero_iff.mpr hM1_B0
          omega
        · have hM1_A0 : ∀ a, ¬ M1 (.inl a) := fun a ha => hM1_A ⟨a, ha⟩
          rcases hTA with ⟨a2, ha2⟩
          have ha2_M : M2 (.inl a2) := (hMpart (.inl a2)).mp ha2 |>.elim (fun h1 => False.elim (hM1_A0 a2 h1)) id
          have hM2_B0 : ∀ b, ¬ M2 (.inr b) := fun b hb => hM2_mix ⟨⟨a2, ha2_M⟩, ⟨b, hb⟩⟩
          rcases cardV_pos_iff.mp (by omega : 0 < cardV n M1) with ⟨x1, hx1M1⟩
          have hb1 : ∃ b1, M1 (.inr b1) ∧ x1 = .inr b1 := by
            cases hxx : x1 with | inl a => exact False.elim (hM1_A0 a (hxx ▸ hx1M1)) | inr b => exact ⟨b, hxx ▸ hx1M1, rfl⟩
          rcases hb1 with ⟨b1, hb1, _⟩
          have hO := (hglue_mid hb1 ha2_M).2.2 (by simp [isPartA, isPartB])
          have hs := hS1_mid_card ha2_M
          dsimp only at hO hs
          rw [hA_inl a2, hB_inl a2] at hs
          rw [hs.1, hs.2] at hO
          have hMB_eq : cardFin n (fun b => M1 (.inr b)) = cardFin n (fun b => T (.inr b)) :=
            cardFin_congr (fun b => ⟨hM1T (.inr b), fun hb => (hMpart (.inr b)).mp hb |>.elim id (fun h2 => False.elim (hM2_B0 b h2))⟩)
          have hMA0 : cardFin n (fun a => M1 (.inl a)) = 0 := cardFin_eq_zero_iff.mpr hM1_A0
          omega

/-- Auxiliary `T ⊆ B` proof of `theorem_no_onesided_cut_le_minDeg_sub_two`. -/
private theorem theorem_no_onesided_cut_le_minDeg_sub_two_B (G : BipGraph n) {δ k : Nat}
    (hb : G.IsBrace) (hδ : 4 ≤ δ) (hmin : G.MinDegAtLeast δ) (hconf : G.IsCycleConformal)
    (hκ : G.HasConnectivity k) (hk4 : 4 ≤ k) (hkδ : k + 2 ≤ δ)
    {T : V n → Prop} (hTcut : G.IsVertexCut T) (hTcard : cardV n T = k)
    (hTB : ∀ a, ¬ T (.inl a)) : False := by
  rcases G.exists_componentDecomp (fun _ => True) T with ⟨r, ⟨cd⟩⟩
  have hr2 : 2 ≤ r := ComponentDecomp.two_le_of_cut G cd hTcut
  let i0 : Fin r := ⟨0, by omega⟩
  let i1 : Fin r := ⟨1, by omega⟩
  have hi10 : i1 ≠ i0 := fun h => by have hv := congrArg Fin.val h; dsimp only [i0, i1] at hv; omega
  let C1 : V n → Prop := cd.CompPiece i0
  let C2 : V n → Prop := fun v => ¬ T v ∧ ¬ C1 v
  let D2 : V n → Prop := cd.CompPiece i1
  have hPart : ∀ v, C1 v ∨ C2 v ∨ T v := fun v => by
    by_cases hT : T v
    · exact Or.inr (Or.inr hT)
    · by_cases hC : C1 v
      · exact Or.inl hC
      · exact Or.inr (Or.inl ⟨hT, hC⟩)
  have hDisj12 : ∀ v, ¬ (C1 v ∧ C2 v) := fun _ ⟨h1, _, h2⟩ => h2 h1
  have hDisj1T : ∀ v, ¬ (C1 v ∧ T v) := fun v ⟨h1, hT⟩ => (G.compOf_subset h1).2 hT
  have hDisj2T : ∀ v, ¬ (C2 v ∧ T v) := fun _ ⟨⟨hnT, _⟩, hT⟩ => hnT hT
  have hNoEdge12 : ∀ u v, C1 u → C2 v → ¬ G.adj u v := fun u v hu hv hadj => by
    rcases cd.piece_closed i0 hu trivial hadj with hT | hC1
    · exact hv.1 hT
    · exact hv.2 hC1
  have hC1_conn : G.ConnectedIn C1 := cd.piece_connected i0
  have hD2_conn : G.ConnectedIn D2 := cd.piece_connected i1
  have hD2_C2 : ∀ v, D2 v → C2 v := fun v hv =>
    ⟨(G.compOf_subset hv).2, fun hv1 => hi10 (cd.piece_disjoint hv hv1)⟩
  have hC1_ne : ∃ w, C1 w := cd.piece_nonempty i0
  have hC2_ne : ∃ w, C2 w := ⟨cd.reps i1, hD2_C2 _ (G.compOf_mem_self (cd.mem i1).1 (cd.mem i1).2)⟩
  have hbnd1 := G.closed_piece_bounds_of_minDeg hb hδ hmin (by omega : cardV n T ≤ k) (by omega : k + 1 ≤ δ)
    hDisj1T hDisj12 hDisj2T hPart hNoEdge12 hC1_ne hC2_ne
  have hbnd2 := G.closed_piece_bounds_of_minDeg hb hδ hmin (by omega : cardV n T ≤ k) (by omega : k + 1 ≤ δ)
    hDisj2T (fun v ⟨h2, h1⟩ => hDisj12 v ⟨h1, h2⟩) hDisj1T
    (fun v => (hPart v).elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim Or.inl (fun h => Or.inr (Or.inr h))))
    (fun u v hu hv hadj => hNoEdge12 v u hv hu (G.adj_symm hadj)) hC2_ne hC1_ne
  have hTA0 : cardFin n (fun a => T (.inl a)) = 0 := cardFin_eq_zero_iff.mpr hTB
  have hTBk : cardFin n (fun b => T (.inr b)) = k := by have := cardV_eq_add T; omega
  have hc1_lo : cardFin n (fun b => C1 (.inr b)) + 2 ≤ cardFin n (fun a => C1 (.inl a)) := by omega
  have hc1_hi : cardFin n (fun a => C1 (.inl a)) + 2 ≤ cardFin n (fun b => C1 (.inr b)) + k := by omega
  have hkC1 : k + 1 ≤ cardV n C1 := by omega
  have hkC2 : k + 1 ≤ cardV n C2 := by omega
  have hmin_touch : ∀ t, T t → ∀ j : Fin r, ∃ u, cd.CompPiece j u ∧ G.adj t u :=
    G.min_cut_touches_every_component hκ cd hTcard hr2
  have hC1_touch' : ∀ t, T t → ∀ u, C1 u → ∃ v, C1 v ∧ G.ReachIn C1 u v ∧ G.adj t v := fun t ht u hu => by
    rcases hmin_touch t ht i0 with ⟨v, hv, hadj⟩
    exact ⟨v, hv, hC1_conn.2 u v hu hv, hadj⟩
  have hC2_touch' : ∀ t, T t → ∀ u, C2 u → ∃ v, C2 v ∧ G.ReachIn C2 u v ∧ G.adj t v := fun t ht u hu => by
    rcases cd.cover u ⟨trivial, hu.1⟩ with ⟨j, hj⟩
    have hj0 : j ≠ i0 := fun heq => hu.2 (by rwa [heq] at hj)
    have hj_sub : ∀ z, cd.CompPiece j z → C2 z := fun z hz =>
      ⟨(G.compOf_subset hz).2, fun hz1 => hj0 (cd.piece_disjoint hz hz1)⟩
    rcases hmin_touch t ht j with ⟨v, hv, hadj⟩
    exact ⟨v, hj_sub v hv, G.reachIn_mono hj_sub ((cd.piece_connected j).2 u v hj hv), hadj⟩
  have hpartB_all : ∀ {v : V n}, T v → isPartB v := fun {v} hv => by
    cases h : v with | inl a => exact False.elim (hTB a (h ▸ hv)) | inr b => simp [isPartB]
  have hcard_B_eq : ∀ {S : V n → Prop}, (∀ v, S v → T v) →
      cardFin n (fun a => S (.inl a)) = 0 ∧ cardFin n (fun b => S (.inr b)) = cardV n S := by
    intro S hST
    have h0 : cardFin n (fun a => S (.inl a)) = 0 := cardFin_eq_zero_iff.mpr (fun a ha => hTB a (hST _ ha))
    have he := cardV_eq_add S
    exact ⟨h0, by omega⟩
  have hglue_B : ∀ (S1 S2 : V n → Prop) (x y : V n),
      (∀ v, S1 v → T v) → (∀ v, S2 v → T v) → (∀ v, T v ↔ S1 v ∨ S2 v) →
      x ≠ y → (∀ v, S1 v ∧ S2 v ↔ v = x ∨ v = y) →
      (∃ p1 : List (V n), G.IsSimplePathIn (fun v => C1 v ∨ S1 v) p1 x y ∧ 3 ≤ p1.length ∧ ∀ s, S1 s → s ∈ p1) →
      (∃ p2 : List (V n), G.IsSimplePathIn (fun v => C2 v ∨ S2 v) p2 x y ∧ 3 ≤ p2.length ∧ ∀ s, S2 s → s ∈ p2) →
      cardFin n (fun a => C1 (.inl a)) + 1 = cardFin n (fun b => C1 (.inr b)) + cardV n S1 := by
    intro S1 S2 x y hS1T hS2T hScov hxy hSinter ⟨p1, hp1, hp1_l, hp1_c⟩ ⟨p2, hp2, hp2_l, hp2_c⟩
    have hb := (G.glue_two_side_cycle_balance hconf hPart hDisj12 hDisj1T hDisj2T hNoEdge12
      hS1T hS2T hScov hxy hSinter hp1 hp1_l hp1_c hp2 hp2_l hp2_c).2.1
      ⟨hpartB_all (hS1T x (hSinter x |>.mpr (Or.inl rfl)).1),
       hpartB_all (hS1T y (hSinter y |>.mpr (Or.inr rfl)).1)⟩
    have hS1B := hcard_B_eq hS1T
    omega
  have hpath_C1 : ∀ (S1 : V n → Prop) (hS1T : ∀ v, S1 v → T v) (x y : V n)
      (hx : S1 x) (hy : S1 y) (hxy : x ≠ y) (h3 : 3 ≤ cardV n S1)
      (hdeg1 : ∀ w, S1 w → w ≠ x → w ≠ y →
        cardV n S1 - 1 ≤ cardV n (fun u => C1 u ∧ G.adj w u) + cardV n (fun u => S1 u ∧ G.adj w u)),
      ∃ p1 : List (V n), G.IsSimplePathIn (fun v => C1 v ∨ S1 v) p1 x y ∧ 3 ≤ p1.length ∧ ∀ s, S1 s → s ∈ p1 :=
    fun S1 hS1T x y hx hy hxy h3 hdeg1 =>
      G.universal_k_cut_path_extension hκ hk4 hTcard hDisj1T hDisj12 hDisj2T hPart hNoEdge12
        hC2_ne hkC1 hC1_touch' hS1T hx hy hxy h3 hdeg1
  have hpath_C2 : ∀ (S2 : V n → Prop) (hS2T : ∀ v, S2 v → T v) (x y : V n)
      (hx : S2 x) (hy : S2 y) (hxy : x ≠ y) (h3 : 3 ≤ cardV n S2)
      (hdeg2 : ∀ w, S2 w → w ≠ x → w ≠ y →
        cardV n S2 - 1 ≤ cardV n (fun u => C2 u ∧ G.adj w u) + cardV n (fun u => S2 u ∧ G.adj w u)),
      ∃ p2 : List (V n), G.IsSimplePathIn (fun v => C2 v ∨ S2 v) p2 x y ∧ 3 ≤ p2.length ∧ ∀ s, S2 s → s ∈ p2 :=
    fun S2 hS2T x y hx hy hxy h3 hdeg2 =>
      G.universal_k_cut_path_extension hκ hk4 hTcard hDisj2T
        (fun v ⟨h2, h1⟩ => hDisj12 v ⟨h1, h2⟩) hDisj1T
        (fun v => (hPart v).elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim Or.inl (fun h => Or.inr (Or.inr h))))
        (fun u v hu hv hadj => hNoEdge12 v u hv hu (G.adj_symm hadj))
        hC1_ne hkC2 hC2_touch' hS2T hx hy hxy h3 hdeg2
  have hear_C1 : ∀ {x y : V n}, T x → T y → x ≠ y →
      ∃ p1 : List (V n), G.IsSimplePathIn (fun v => C1 v ∨ v = x ∨ v = y) p1 x y ∧
        3 ≤ p1.length ∧ ∀ s, (s = x ∨ s = y) → s ∈ p1 := by
    intro x y hxT hyT hxy
    rcases hmin_touch x hxT i0 with ⟨ux, hux, hadjx⟩
    rcases hmin_touch y hyT i0 with ⟨uy, huy, hadjy⟩
    rcases single_ear_path G C1 hC1_conn hxy (fun h => hDisj1T x ⟨h, hxT⟩) (fun h => hDisj1T y ⟨h, hyT⟩)
      hux huy hadjx (G.adj_symm hadjy) with ⟨p1, hp1, hp1_l, _⟩
    exact ⟨p1, hp1, hp1_l, fun s hs => hs.elim
      (fun h => h ▸ mem_of_firstOpt_eq ((bip_firstOpt_eq p1).symm.trans hp1.2.2.1))
      (fun h => h ▸ mem_of_lastOpt_eq ((bip_lastOpt_eq p1).symm.trans hp1.2.2.2.1))⟩
  have hear_C2 : ∀ {x y : V n}, T x → T y → x ≠ y →
      ∃ p2 : List (V n), G.IsSimplePathIn (fun v => C2 v ∨ v = x ∨ v = y) p2 x y ∧
        3 ≤ p2.length ∧ ∀ s, (s = x ∨ s = y) → s ∈ p2 := by
    intro x y hxT hyT hxy
    rcases hmin_touch x hxT i1 with ⟨ux, hux, hadjx⟩
    rcases hmin_touch y hyT i1 with ⟨uy, huy, hadjy⟩
    rcases single_ear_path G D2 hD2_conn hxy (fun h => (hD2_C2 x h).1 hxT) (fun h => (hD2_C2 y h).1 hyT)
      hux huy hadjx (G.adj_symm hadjy) with ⟨p2, hp2, hp2_l, _⟩
    exact ⟨p2, G.isSimplePathIn_mono (fun v hv => hv.elim (fun h => Or.inl (hD2_C2 v h)) Or.inr) hp2,
      hp2_l, fun s hs => hs.elim
        (fun h => h ▸ mem_of_firstOpt_eq ((bip_firstOpt_eq p2).symm.trans hp2.2.2.1))
        (fun h => h ▸ mem_of_lastOpt_eq ((bip_lastOpt_eq p2).symm.trans hp2.2.2.2.1))⟩
  -- Apply Exact Partition Lemma with `bonus = 1` (`k + 2 ≤ δ`).
  rcases G.exact_partition_lemma_gen hmin (by omega : 1 ≤ 1) hkδ
    hPart hDisj12 hDisj1T hDisj2T hNoEdge12 hTcard with
    ⟨M1, M2, hM1T, hM2T, hMpart, hMdisj, hM1_deg, hM2_deg⟩
  let m := cardV n M1
  have hm_sum : m + cardV n M2 = k := by
    have hu := cardV_union_disjoint hMdisj
    have hc : cardV n (fun v => M1 v ∨ M2 v) = k := by
      rw [← hTcard]; exact cardV_congr (fun v => (hMpart v).symm)
    omega
  by_cases hm1 : m ≤ 1
  · have hx_ex : ∃ x y : V n, T x ∧ T y ∧ x ≠ y ∧ ∀ w, T w → w ≠ x → w ≠ y → M2 w := by
      by_cases hm0 : m = 0
      · dsimp only [m] at hm0
        rcases two_distinct_of_card_ge_two (by omega : 2 ≤ cardV n T) with ⟨x, y, hxT, hyT, hxy⟩
        exact ⟨x, y, hxT, hyT, hxy, fun w hwT _ _ => (hMpart w).mp hwT |>.elim
          (fun h1 => False.elim (by have := cardV_pos_iff.mpr ⟨w, h1⟩; omega)) id⟩
      · rcases unique_of_card_eq_one (by omega : cardV n M1 = 1) with ⟨x, hx1, hx_u⟩
        have hsp := cardV_add_compl T (fun v => v = x)
        have h1 : cardV n (fun v => T v ∧ v = x) = 1 := by
          rw [← cardV_singleton x]; exact cardV_congr (fun v => ⟨fun h => h.2, fun h => ⟨h ▸ hM1T x hx1, h⟩⟩)
        have hpos : 0 < cardV n (fun v => T v ∧ ¬ (v = x)) := by omega
        rcases cardV_pos_iff.mp hpos with ⟨y, hyT, hyx⟩
        exact ⟨x, y, hM1T x hx1, hyT, Ne.symm hyx, fun w hwT hwx _ => (hMpart w).mp hwT |>.elim
          (fun h1' => False.elim (hwx (hx_u w h1'))) id⟩
    rcases hx_ex with ⟨x, y, hxT, hyT, hxy, hM2_rest⟩
    let S1 : V n → Prop := fun v => v = x ∨ v = y
    have hS1_2 : cardV n S1 = 2 := by
      have hu := cardV_union_disjoint (P := fun v => v = x) (Q := fun v => v = y) (fun _ ⟨e1, e2⟩ => hxy (e1.symm.trans e2))
      rw [cardV_singleton, cardV_singleton] at hu; exact hu
    have heq := hglue_B S1 T x y
      (fun _ h => h.elim (fun e => e ▸ hxT) (fun e => e ▸ hyT)) (fun _ h => h)
      (fun v => ⟨fun hT => Or.inr hT, fun h => h.elim (fun hs => hs.elim (fun e => e ▸ hxT) (fun e => e ▸ hyT)) id⟩)
      hxy (fun v => ⟨fun h => h.1, fun h => ⟨h, h.elim (fun e => e ▸ hxT) (fun e => e ▸ hyT)⟩⟩)
      (hear_C1 hxT hyT hxy)
      (hpath_C2 T (fun _ h => h) x y hxT hyT hxy (by omega) (fun w hw hwx hwy => by
        have hwM2 := hM2_rest w hw hwx hwy
        have h2 := hM2_deg w hwM2
        have hsub : cardV n (fun u => M2 u ∧ G.adj w u) ≤ cardV n (fun u => T u ∧ G.adj w u) :=
          cardV_mono (fun u ⟨h, ha⟩ => ⟨hM2T u h, ha⟩)
        omega))
    omega
  · by_cases hmk1 : k - 1 ≤ m
    · have hM2_le1 : cardV n M2 ≤ 1 := by omega
      have hy_ex : ∃ x y : V n, T x ∧ T y ∧ x ≠ y ∧ ∀ w, T w → w ≠ x → w ≠ y → M1 w := by
        by_cases hM20 : cardV n M2 = 0
        · rcases two_distinct_of_card_ge_two (by omega : 2 ≤ cardV n T) with ⟨x, y, hxT, hyT, hxy⟩
          exact ⟨x, y, hxT, hyT, hxy, fun w hwT _ _ => (hMpart w).mp hwT |>.elim id
            (fun h2 => False.elim (by have := cardV_pos_iff.mpr ⟨w, h2⟩; omega))⟩
        · rcases unique_of_card_eq_one (by omega : cardV n M2 = 1) with ⟨y, hy2, hy_u⟩
          have hsp := cardV_add_compl T (fun v => v = y)
          have h1 : cardV n (fun v => T v ∧ v = y) = 1 := by
            rw [← cardV_singleton y]; exact cardV_congr (fun v => ⟨fun h => h.2, fun h => ⟨h ▸ hM2T y hy2, h⟩⟩)
          have hpos : 0 < cardV n (fun v => T v ∧ ¬ (v = y)) := by omega
          rcases cardV_pos_iff.mp hpos with ⟨x, hxT, hxy⟩
          exact ⟨x, y, hxT, hM2T y hy2, hxy, fun w hwT _ hwy => (hMpart w).mp hwT |>.elim id
            (fun h2' => False.elim (hwy (hy_u w h2')))⟩
      rcases hy_ex with ⟨x, y, hxT, hyT, hxy, hM1_rest⟩
      let S2 : V n → Prop := fun v => v = x ∨ v = y
      have heq := hglue_B T S2 x y
        (fun _ h => h) (fun _ h => h.elim (fun e => e ▸ hxT) (fun e => e ▸ hyT))
        (fun v => ⟨fun hT => Or.inl hT, fun h => h.elim id (fun hs => hs.elim (fun e => e ▸ hxT) (fun e => e ▸ hyT))⟩)
        hxy (fun v => ⟨fun h => h.2, fun h => ⟨h.elim (fun e => e ▸ hxT) (fun e => e ▸ hyT), h⟩⟩)
        (hpath_C1 T (fun _ h => h) x y hxT hyT hxy (by omega) (fun w hw hwx hwy => by
          have hwM1 := hM1_rest w hw hwx hwy
          have h1 := hM1_deg w hwM1
          have hsub : cardV n (fun u => M1 u ∧ G.adj w u) ≤ cardV n (fun u => T u ∧ G.adj w u) :=
            cardV_mono (fun u ⟨h, ha⟩ => ⟨hM1T u h, ha⟩)
          omega))
        (hear_C2 hxT hyT hxy)
      omega
    · -- 2 ≤ m ≤ k - 2
      have hm2 : 2 ≤ m := by omega
      have hm2_k2 : 2 ≤ cardV n M2 := by omega
      rcases cardV_pos_iff.mp (by omega : 0 < cardV n M1) with ⟨x1, hx1M1⟩
      rcases two_distinct_of_card_ge_two hm2_k2 with ⟨x2, y2, hx2M2, hy2M2, hxy2⟩
      -- Cycle 1: S1 = M1 ∪ {x2}, S2 = M2 ∪ {x1}
      have hcyc1 : cardFin n (fun a => C1 (.inl a)) = cardFin n (fun b => C1 (.inr b)) + m := by
        let S1 : V n → Prop := fun v => M1 v ∨ v = x2
        let S2 : V n → Prop := fun v => M2 v ∨ v = x1
        have hxy1 : x1 ≠ x2 := fun e => hMdisj x1 ⟨hx1M1, e ▸ hx2M2⟩
        have hS1_c : cardV n S1 = m + 1 := by
          have hu := cardV_union_disjoint (P := M1) (Q := fun v => v = x2) (fun _ ⟨h1, e⟩ => hMdisj x2 ⟨e ▸ h1, hx2M2⟩)
          rw [cardV_singleton] at hu; dsimp only [S1, m]; omega
        have hS2_c : cardV n S2 = (k - m) + 1 := by
          have hu := cardV_union_disjoint (P := M2) (Q := fun v => v = x1) (fun _ ⟨h2, e⟩ => hMdisj x1 ⟨hx1M1, e ▸ h2⟩)
          rw [cardV_singleton] at hu; dsimp only [S2]; omega
        have heq := hglue_B S1 S2 x1 x2
          (fun _ h => h.elim (hM1T _) (fun e => e ▸ hM2T x2 hx2M2))
          (fun _ h => h.elim (hM2T _) (fun e => e ▸ hM1T x1 hx1M1))
          (fun v => ⟨fun hT => (hMpart v).mp hT |>.elim (fun h1 => Or.inl (Or.inl h1)) (fun h2 => Or.inr (Or.inl h2)),
            fun h => h.elim (fun hs => hs.elim (hM1T _) (fun e => e ▸ hM2T x2 hx2M2))
              (fun hs => hs.elim (hM2T _) (fun e => e ▸ hM1T x1 hx1M1))⟩)
          hxy1
          (fun v => ⟨by rintro ⟨h1 | rfl, h2 | rfl⟩; exact False.elim (hMdisj v ⟨h1, h2⟩); exact Or.inl rfl; exact Or.inr rfl; exact Or.inr rfl,
            by rintro (rfl | rfl); exact ⟨Or.inl hx1M1, Or.inr rfl⟩; exact ⟨Or.inr rfl, Or.inl hx2M2⟩⟩)
          (hpath_C1 S1 (fun _ h => h.elim (hM1T _) (fun e => e ▸ hM2T x2 hx2M2)) x1 x2 (Or.inl hx1M1) (Or.inr rfl) hxy1 (by omega)
            (fun w hw _ hwx2 => by
              have hw1 : M1 w := hw.elim id (fun e => False.elim (hwx2 e))
              have h1 := hM1_deg w hw1
              have hsub : cardV n (fun u => M1 u ∧ G.adj w u) ≤ cardV n (fun u => S1 u ∧ G.adj w u) :=
                cardV_mono (fun u ⟨h, ha⟩ => ⟨Or.inl h, ha⟩)
              omega))
          (hpath_C2 S2 (fun _ h => h.elim (hM2T _) (fun e => e ▸ hM1T x1 hx1M1)) x1 x2 (Or.inr rfl) (Or.inl hx2M2) hxy1 (by omega)
            (fun w hw hwx1 _ => by
              have hw2 : M2 w := hw.elim id (fun e => False.elim (hwx1 e))
              have h2 := hM2_deg w hw2
              have hsub : cardV n (fun u => M2 u ∧ G.adj w u) ≤ cardV n (fun u => S2 u ∧ G.adj w u) :=
                cardV_mono (fun u ⟨h, ha⟩ => ⟨Or.inl h, ha⟩)
              omega))
        omega
      -- Cycle 2: S1' = M1 ∪ {x2, y2}, S2' = M2
      have hcyc2 : cardFin n (fun a => C1 (.inl a)) = cardFin n (fun b => C1 (.inr b)) + m + 1 := by
        let S1' : V n → Prop := fun v => M1 v ∨ v = x2 ∨ v = y2
        have hx21 : x2 ≠ y2 := hxy2
        have hS1'_c : cardV n S1' = m + 2 := by
          have hu1 := cardV_union_disjoint (P := M1) (Q := fun v => v = x2 ∨ v = y2)
            (by rintro v ⟨h1, rfl | rfl⟩; exact hMdisj _ ⟨h1, hx2M2⟩; exact hMdisj _ ⟨h1, hy2M2⟩)
          have hu2 := cardV_union_disjoint (P := fun v => v = x2) (Q := fun v => v = y2) (fun _ ⟨e1, e2⟩ => hxy2 (e1.symm.trans e2))
          rw [cardV_singleton, cardV_singleton] at hu2
          dsimp only [S1', m]; omega
        have hp1' := hpath_C1 S1' (fun _ h => h.elim (hM1T _) (fun hs => hs.elim (fun e => e ▸ hM2T x2 hx2M2) (fun e => e ▸ hM2T y2 hy2M2)))
          x2 y2 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hxy2 (by omega)
          (fun w hw hwx2 hwy2 => by
            have hw1 : M1 w := hw.elim id (fun hs => hs.elim (fun e => False.elim (hwx2 e)) (fun e => False.elim (hwy2 e)))
            have h1 := hM1_deg w hw1
            have hsub : cardV n (fun u => M1 u ∧ G.adj w u) ≤ cardV n (fun u => S1' u ∧ G.adj w u) :=
              cardV_mono (fun u ⟨h, ha⟩ => ⟨Or.inl h, ha⟩)
            omega)
        have hp2' : ∃ p2 : List (V n), G.IsSimplePathIn (fun v => C2 v ∨ M2 v) p2 x2 y2 ∧
            3 ≤ p2.length ∧ ∀ s, M2 s → s ∈ p2 := by
          by_cases hM2_2 : cardV n M2 = 2
          · rcases hear_C2 (hM2T x2 hx2M2) (hM2T y2 hy2M2) hxy2 with ⟨p2, hp2, hp2_l, _⟩
            refine ⟨p2, G.isSimplePathIn_mono (fun v hv => hv.elim Or.inl
              (fun hs => Or.inr (hs.elim (fun e => e ▸ hx2M2) (fun e => e ▸ hy2M2)))) hp2,
              hp2_l, fun s hs => ?_⟩
            have hsu : s = x2 ∨ s = y2 := Classical.byContradiction fun hne => by
              have hc2 : cardV n (fun v => v = x2 ∨ v = y2) = 2 := by
                have hu := cardV_union_disjoint (P := fun v => v = x2) (Q := fun v => v = y2) (fun _ ⟨e1, e2⟩ => hxy2 (e1.symm.trans e2))
                rw [cardV_singleton, cardV_singleton] at hu; exact hu
              have hlt : cardV n (fun v => v = x2 ∨ v = y2) < cardV n M2 :=
                cardV_strict_mono (fun _ h => h.elim (fun e => e ▸ hx2M2) (fun e => e ▸ hy2M2)) ⟨s, hne, hs⟩
              omega
            rcases hsu with rfl | rfl
            · exact mem_of_firstOpt_eq ((bip_firstOpt_eq p2).symm.trans hp2.2.2.1)
            · exact mem_of_lastOpt_eq ((bip_lastOpt_eq p2).symm.trans hp2.2.2.2.1)
          · exact hpath_C2 M2 hM2T x2 y2 hx2M2 hy2M2 hxy2 (by omega)
              (fun w hw _ _ => by have := hM2_deg w hw; omega)
        have heq := hglue_B S1' M2 x2 y2
          (fun _ h => h.elim (hM1T _) (fun hs => hs.elim (fun e => e ▸ hM2T x2 hx2M2) (fun e => e ▸ hM2T y2 hy2M2)))
          hM2T
          (fun v => ⟨fun hT => (hMpart v).mp hT |>.elim (fun h1 => Or.inl (Or.inl h1)) Or.inr,
            fun h => h.elim (fun hs => hs.elim (hM1T _) (fun e => e.elim (fun r => r ▸ hM2T x2 hx2M2) (fun r => r ▸ hM2T y2 hy2M2))) (hM2T v)⟩)
          hxy2
          (fun v => ⟨by rintro ⟨h1 | h2 | h3, hv2⟩; exact False.elim (hMdisj v ⟨h1, hv2⟩); exact Or.inl h2; exact Or.inr h3,
            by rintro (rfl | rfl); exact ⟨Or.inr (Or.inl rfl), hx2M2⟩; exact ⟨Or.inr (Or.inr rfl), hy2M2⟩⟩)
          hp1' hp2'
        omega
      omega

/-- **No One-Sided Cut at `k ≤ δ(G) - 2`**:
For every cycle-conformal brace with `δ(G) ≥ 4`, NO one-sided minimum `k`-cut exists with `4 ≤ k ≤ δ(G) - 2`.
Uses only Lean core axioms. -/
theorem theorem_no_onesided_cut_le_minDeg_sub_two (G : BipGraph n) {δ k : Nat}
    (hb : G.IsBrace) (hδ : 4 ≤ δ) (hmin : G.MinDegAtLeast δ) (hconf : G.IsCycleConformal)
    (hκ : G.HasConnectivity k) (hk4 : 4 ≤ k) (hkδ : k + 2 ≤ δ)
    {T : V n → Prop} (hTcut : G.IsVertexCut T) (hTcard : cardV n T = k)
    (h1side : (∀ a, ¬ T (.inl a)) ∨ (∀ b, ¬ T (.inr b))) : False := by
  rcases h1side with hTB | hTA
  · exact G.theorem_no_onesided_cut_le_minDeg_sub_two_B hb hδ hmin hconf hκ hk4 hkδ hTcut hTcard hTB
  · exact G.flip.theorem_no_onesided_cut_le_minDeg_sub_two_B (G.isBrace_flip hb) hδ
      (G.minDegAtLeast_flip hmin) (G.isCycleConformal_flip hconf) (G.hasConnectivity_flip hκ)
      hk4 hkδ (by simpa [IsVertexCut] using G.isVertexCutIn_flip hTcut)
      (by rw [cardV_flip]; exact hTcard) (fun a => by simpa [flipV] using hTA a)

/-- Auxiliary `T ⊆ B` proof of `theorem_no_onesided_cut_regular`. -/
private theorem theorem_no_onesided_cut_regular_B (G : BipGraph n) {ℓ k : Nat}
    (hb : G.IsBrace) (hℓ : 5 ≤ ℓ) (hreg : G.IsRegular ℓ) (hconf : G.IsCycleConformal)
    (hκ : G.HasConnectivity k) (hk4 : 4 ≤ k) (hkℓ : k + 1 ≤ ℓ)
    {C1 T : V n → Prop} (hatom : G.IsAtom k C1 T) (hTB : ∀ a, ¬ T (.inl a)) : False := by
  rcases hatom with ⟨hTcut, hTcard, ⟨r, cd, i0, rfl⟩, hmin_atom⟩
  let C1' := cd.CompPiece i0
  have hr2 : 2 ≤ r := ComponentDecomp.two_le_of_cut G cd hTcut
  let C2 : V n → Prop := fun v => ¬ T v ∧ ¬ C1' v
  have hPart : ∀ v, C1' v ∨ C2 v ∨ T v := fun v => by
    by_cases hT : T v; exact Or.inr (Or.inr hT)
    by_cases hC : C1' v; exact Or.inl hC
    exact Or.inr (Or.inl ⟨hT, hC⟩)
  have hDisj1T : ∀ v, ¬ (C1' v ∧ T v) := fun v ⟨h1, hT⟩ => (G.compOf_subset h1).2 hT
  have hDisj12 : ∀ v, ¬ (C1' v ∧ C2 v) := fun _ ⟨h1, _, h2⟩ => h2 h1
  have hDisj2T : ∀ v, ¬ (C2 v ∧ T v) := fun _ ⟨⟨hnT, _⟩, hT⟩ => hnT hT
  have hNoEdge : ∀ u v, C1' u → C2 v → ¬ G.adj u v := fun u v hu hv hadj => by
    rcases cd.piece_closed i0 hu trivial hadj with hT | hC1
    · exact hv.1 hT
    · exact hv.2 hC1
  let i1 : Fin r := ⟨if i0.1 = 0 then 1 else 0, by split <;> omega⟩
  have hi10 : i1 ≠ i0 := fun h => by
    have hv := congrArg Fin.val h; dsimp only [i1] at hv; split at hv <;> omega
  have hC1_ne : ∃ w, C1' w := cd.piece_nonempty i0
  have hC2_ne : ∃ w, C2 w := ⟨cd.reps i1, (cd.mem i1).2, fun hm =>
    hi10 (cd.piece_disjoint (G.compOf_mem_self (cd.mem i1).1 (cd.mem i1).2) hm)⟩
  have hbnd := G.closed_piece_bounds_of_minDeg hb (by omega) (G.isRegular_minDeg hreg)
    (by omega : cardV n T ≤ k) hkℓ hDisj1T hDisj12 hDisj2T hPart hNoEdge hC1_ne hC2_ne
  have hkC1 : k + 1 ≤ cardV n C1' := by omega
  have hTA0 : cardFin n (fun a => T (.inl a)) = 0 := cardFin_eq_zero_iff.mpr hTB
  have hTBk : cardFin n (fun b => T (.inr b)) = k := by
    have := cardV_eq_add T; omega
  let c1 := cardFin n (fun a => C1' (.inl a)) - cardFin n (fun b => C1' (.inr b))
  have hc1_ge2 : 2 ≤ c1 := by omega
  have hc1_le : c1 ≤ k - 2 := by omega
  have hc1_eq : cardFin n (fun b => C1' (.inr b)) + c1 = cardFin n (fun a => C1' (.inl a)) := by omega
  -- Double counting E(C1'A, TB) = ℓ * c1
  let f : V n → Nat := fun t => cardV n (fun u => C1' u ∧ G.adj t u)
  let TL := listOfPred (allV n) T
  have hTL_len : TL.length = k := by
    dsimp only [TL]; rw [length_listOfPred]; exact hTcard
  have hTL_nd : TL.Nodup := nodup_listOfPred (nodup_allV n) T
  have hTL_mem : ∀ x, x ∈ TL ↔ T x := fun x => by
    rw [mem_listOfPred]; exact ⟨fun h => h.2, fun h => ⟨mem_allV x, h⟩⟩
  have hsum_eq : listSum TL f = ℓ * c1 := by
    let C1A := fun a => C1' (.inl a)
    let C1B := fun b => C1' (.inr b)
    let TB := fun b => T (.inr b)
    have hE_all_A : G.edgeCountAB C1A (fun _ => True) = cardFin n C1A * ℓ :=
      G.edgeCountAB_left_all C1A (fun a _ => by simpa [deg_inl] using hreg (.inl a))
    have hE_split_A : G.edgeCountAB C1A (fun _ => True) = G.edgeCountAB C1A C1B + G.edgeCountAB C1A TB := by
      have hc : G.edgeCountAB C1A (fun _ => True) = G.edgeCountAB C1A (fun b => C1B b ∨ TB b) := by
        unfold edgeCountAB
        apply listSum_congr; intro a _
        apply cardFin_congr; intro b
        constructor
        · rintro ⟨ha, _, hadj⟩
          rcases cd.piece_closed i0 ha trivial ((G.adj_inl_inr a b).mpr hadj) with hTb | hC1b
          · exact ⟨ha, Or.inr hTb, hadj⟩
          · exact ⟨ha, Or.inl hC1b, hadj⟩
        · rintro ⟨ha, _, hadj⟩; exact ⟨ha, trivial, hadj⟩
      rw [hc]
      exact G.edgeCountAB_add_right C1A C1B TB (fun b ⟨h1, h2⟩ => hDisj1T (.inr b) ⟨h1, h2⟩)
    have hE_all_B : G.edgeCountAB (fun _ => True) C1B = cardFin n C1B * ℓ :=
      G.edgeCountAB_right_all C1B (fun b _ => by simpa [deg_inr] using hreg (.inr b))
    have hE_eq_B : G.edgeCountAB (fun _ => True) C1B = G.edgeCountAB C1A C1B := by
      unfold edgeCountAB
      apply listSum_congr; intro a _
      apply cardFin_congr; intro b
      constructor
      · rintro ⟨_, hb, hadj⟩
        rcases cd.piece_closed i0 hb trivial ((G.adj_inr_inl b a).mpr hadj) with hTa | hC1a
        · exact False.elim (hTB a hTa)
        · exact ⟨hC1a, hb, hadj⟩
      · rintro ⟨_, hb, hadj⟩; exact ⟨trivial, hb, hadj⟩
    have hE_TB : G.edgeCountAB C1A TB = ℓ * c1 := by
      have hmul : cardFin n C1B * ℓ + c1 * ℓ = cardFin n C1A * ℓ := by
        rw [← Nat.add_mul, hc1_eq]
      have hcomm : ℓ * c1 = c1 * ℓ := Nat.mul_comm ℓ c1
      rw [hE_all_A] at hE_split_A
      rw [hE_eq_B] at hE_all_B
      rw [hE_all_B] at hE_split_A
      rw [← hmul] at hE_split_A
      omega
    -- Link G.edgeCountAB C1A TB = listSum TL f
    have hswap : ∀ (lA lB : List (Fin n)) (g : Fin n → Fin n → Nat),
        listSum lA (fun a => listSum lB (fun b => g a b)) =
        listSum lB (fun b => listSum lA (fun a => g a b)) := by
      intro lA lB g
      induction lA with
      | nil =>
        rw [listSum_nil]
        induction lB with
        | nil => rw [listSum_nil]
        | cons b bs ih => rw [listSum_cons, listSum_nil, Nat.zero_add, ← ih]
      | cons a as ih =>
        rw [listSum_cons, ih]
        clear ih
        induction lB with
        | nil => simp only [listSum_nil]
        | cons b bs ih =>
          rw [listSum_cons, listSum_cons, listSum_cons]
          rw [← ih, listSum_cons]
          omega
    have hcard_listSum_dec : ∀ (P : Fin n → Prop) [DecidablePred P],
        cardFin n P = listSum (List.finRange n) (fun x => if P x then 1 else 0) := by
      intro P _
      have haux : ∀ l : List (Fin n), listCard l P = listSum l (fun x => if P x then 1 else 0) := by
        intro l; induction l with
        | nil => rfl
        | cons x xs ih =>
          rw [listCard_cons, listSum_cons, ih]
          by_cases hx : P x <;> simp [hx]
      exact haux (List.finRange n)
    have hE_B_sum : G.edgeCountAB C1A TB =
        listSum (List.finRange n) (fun b => if T (.inr b) then f (.inr b) else 0) := by
      unfold edgeCountAB
      have h1 : listSum (List.finRange n) (fun a => cardFin n (fun b => C1A a ∧ TB b ∧ G.adjAB a b)) =
          listSum (List.finRange n) (fun a => listSum (List.finRange n)
            (fun b => if C1A a ∧ TB b ∧ G.adjAB a b then 1 else 0)) :=
        listSum_congr (fun a _ => hcard_listSum_dec (fun b => C1A a ∧ TB b ∧ G.adjAB a b))
      rw [h1, hswap]
      apply listSum_congr; intro b _
      by_cases hb : T (.inr b)
      · simp only [hb, ite_true]
        have hf_eq : f (.inr b) = cardFin n (fun a => C1A a ∧ TB b ∧ G.adjAB a b) := by
          dsimp only [f]
          rw [cardV_eq_add]
          have hB0 : cardFin n (fun b' => C1' (.inr b') ∧ G.adj (.inr b) (.inr b')) = 0 :=
            cardFin_eq_zero_iff.mpr (fun b' h => G.adj_inr_inr _ _ h.2)
          rw [hB0, Nat.add_zero]
          exact cardFin_congr (fun a => ⟨fun ⟨ha, hadj⟩ => ⟨ha, hb, hadj⟩, fun ⟨ha, _, hadj⟩ => ⟨ha, hadj⟩⟩)
        rw [hf_eq, hcard_listSum_dec (fun a => C1A a ∧ TB b ∧ G.adjAB a b)]
      · simp only [hb, ite_false]
        clear h1
        have hz : ∀ l : List (Fin n), listSum l (fun a => if C1A a ∧ TB b ∧ G.adjAB a b then 1 else 0) = 0 := by
          intro l; induction l with
          | nil => rfl
          | cons a as ih => rw [listSum_cons, ih]; simp [TB, hb]
        exact hz (List.finRange n)
    have hsum_allV : listSum (List.finRange n) (fun b => if T (.inr b) then f (.inr b) else 0) =
        listSum (allV n) (fun t => if T t then f t else 0) := by
      rw [allV, listSum_append]
      have hL_map : ∀ (α β : Type _) (l : List α) (m : α → β) (h : β → Nat),
          listSum (l.map m) h = listSum l (fun x => h (m x)) := by
        intro α β l m h; induction l with | nil => rfl | cons x xs ih => simp [listSum_cons, ih]
      rw [hL_map _ _ (List.finRange n) Sum.inl _, hL_map _ _ (List.finRange n) Sum.inr _]
      have hA0 : listSum (List.finRange n) (fun a => if T (.inl a) then f (.inl a) else 0) = 0 := by
        have : ∀ l : List (Fin n), listSum l (fun a => if T (.inl a) then f (.inl a) else 0) = 0 := by
          intro l; induction l with | nil => rfl | cons a as ih => simp [listSum_cons, hTB a, ih]
        exact this (List.finRange n)
      rw [hA0, Nat.zero_add]
    have hsum_TL : listSum (allV n) (fun t => if T t then f t else 0) = listSum TL f := by
      have aux : ∀ l : List (V n), listSum (listOfPred l T) f = listSum l (fun t => if T t then f t else 0) := by
        intro l; induction l with
        | nil => rfl
        | cons x xs ih =>
          dsimp only [listOfPred]
          split
          · rename_i hx; simp only [listSum_cons, hx, ite_true, ih]
          · rename_i hnx; simp only [listSum_cons, hnx, ite_false, Nat.zero_add, ih]
      exact (aux (allV n)).symm
    omega
  -- Sort TL non-decreasingly by `f`
  let Ls := sortByNat f TL
  have hLs_len : Ls.length = k := (length_sortByNat f TL).trans hTL_len
  have hLs_nd : Ls.Nodup := nodup_sortByNat f hTL_nd
  have hLs_mem : ∀ x, x ∈ Ls ↔ T x := fun x => (mem_sortByNat f x TL).trans (hTL_mem x)
  have hLs_sorted : IsSortedBy f Ls := isSortedBy_sortByNat f TL
  have hLs_sum : listSum Ls f = ℓ * c1 := (listSum_sortByNat f f TL).trans hsum_eq
  have hf_le_deg : ∀ t, f t ≤ ℓ := fun t => by
    have h1 : f t ≤ G.deg t := by rw [deg]; exact cardV_mono (fun _ h => h.2)
    have := hreg t; omega
  -- Helper: bounding listSum l f when prefix is ≤ M and suffix is ≤ ℓ
  have hsum_split_bound : ∀ (l : List (V n)) (p M : Nat),
      p ≤ l.length →
      (∀ i (hi : i < l.length), i < p → f (l[i]'hi) ≤ M) →
      (∀ x ∈ l, f x ≤ ℓ) →
      listSum l f ≤ p * M + (l.length - p) * ℓ := by
    intro l
    induction l with
    | nil => intro p M hp _ _; simp at hp; simp [hp, listSum_nil]
    | cons x xs ih =>
      intro p M hp hpre hmax
      cases p with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add, List.length_cons, Nat.sub_zero, listSum_cons]
        have hx := hmax x List.mem_cons_self
        have hxs := ih 0 M (Nat.zero_le _) (fun i _ hi => absurd hi (Nat.not_lt_zero i))
          (fun y hy => hmax y (List.mem_cons_of_mem x hy))
        simp only [Nat.zero_mul, Nat.zero_add, Nat.sub_zero] at hxs
        rw [Nat.add_mul, Nat.one_mul]
        omega
      | succ p' =>
        simp only [List.length_cons] at hp ⊢
        have hx : f x ≤ M := hpre 0 (by simp) (by omega)
        have hpre' : ∀ i (hi : i < xs.length), i < p' → f (xs[i]'hi) ≤ M := fun i hi hip =>
          hpre (i + 1) (by simpa using Nat.succ_lt_succ hi) (by omega)
        have hxs := ih p' M (by omega) hpre' (fun y hy => hmax y (List.mem_cons_of_mem x hy))
        rw [listSum_cons]
        have : xs.length + 1 - (p' + 1) = xs.length - p' := by omega
        rw [this, Nat.succ_mul]
        omega
  -- Suffix xs of length c1 + 1
  let d := k - (c1 + 1)
  let xs := Ls.drop d
  have hxs_len : xs.length = c1 + 1 := by
    dsimp only [xs, d]; rw [List.length_drop, hLs_len]; omega
  have hxs_nd : xs.Nodup := hLs_nd.drop
  have hxs_T : ∀ x ∈ xs, T x := fun x hx => (hLs_mem x).mp (List.mem_of_mem_drop hx)
  have hxs_deg : ∀ i : Fin xs.length, 2 ≤ i.1 →
      i.1 + 1 ≤ cardV n (fun u => C1' u ∧ G.adj (xs[i.1]'i.2) u) := by
    intro ⟨i, hi⟩ hi2
    dsimp only at hi2
    change i + 1 ≤ f (xs[i]'hi)
    exact Classical.byContradiction fun hlt => by
      have hfi : f (xs[i]'hi) ≤ i := by omega
      let p := d + i
      have hp_lt : p < Ls.length := by rw [hLs_len]; dsimp only [p, d]; omega
      have hxp : xs[i]'hi = Ls[p]'hp_lt := by
        dsimp only [xs, p]; rw [List.getElem_drop]
      have hpre : ∀ j (hj : j < Ls.length), j < p + 1 → f (Ls[j]'hj) ≤ i := by
        intro j hj hjp
        have hle := isSortedBy_getElem_le hLs_sorted hj hp_lt (by omega)
        rw [← hxp] at hle
        omega
      have hbd := hsum_split_bound Ls (p + 1) i (by omega) hpre
        (fun x _ => hf_le_deg x)
      rw [hLs_sum, hLs_len] at hbd
      have hlen_sub : k - (p + 1) = c1 - i := by dsimp only [p, d]; omega
      rw [hlen_sub] at hbd
      have hmul_sub : (c1 - i) * ℓ + i * ℓ = c1 * ℓ := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by rw [hxs_len] at hi; omega)]
      have hc1_comm : ℓ * c1 = c1 * ℓ := Nat.mul_comm ℓ c1
      rw [hc1_comm] at hbd
      have hcmp : i * ℓ ≤ (p + 1) * i := by omega
      have hmul_comm : (p + 1) * i = i * (p + 1) := Nat.mul_comm _ _
      rw [hmul_comm] at hcmp
      have hℓ_le : ℓ ≤ p + 1 := Nat.le_of_mul_le_mul_left hcmp (by omega)
      dsimp only [p, d] at hℓ_le
      have : c1 + 1 ≤ i := by omega
      rw [hxs_len] at hi
      omega
  exact G.atom_one_sided_cyclability_contradiction hconf hκ hk4
    ⟨hTcut, hTcard, ⟨r, cd, i0, rfl⟩, hmin_atom⟩ hkC1 hTB hc1_ge2 hc1_eq
    xs hxs_nd hxs_len hxs_T hxs_deg

/-- **No One-Sided Cut in `ℓ`-Regular Brace (`5 ≤ ℓ`, `4 ≤ k ≤ ℓ - 1`)**:
Uses only Lean core axioms. -/
theorem theorem_no_onesided_cut_regular (G : BipGraph n) {ℓ k : Nat}
    (hb : G.IsBrace) (hℓ : 5 ≤ ℓ) (hreg : G.IsRegular ℓ) (hconf : G.IsCycleConformal)
    (hκ : G.HasConnectivity k) (hk4 : 4 ≤ k) (hkℓ : k + 1 ≤ ℓ)
    {C1 T : V n → Prop} (hatom : G.IsAtom k C1 T)
    (h1side : (∀ a, ¬ T (.inl a)) ∨ (∀ b, ¬ T (.inr b))) : False := by
  rcases h1side with hTB | hTA
  · exact G.theorem_no_onesided_cut_regular_B hb hℓ hreg hconf hκ hk4 hkℓ hatom hTB
  · exact G.flip.theorem_no_onesided_cut_regular_B (G.isBrace_flip hb) hℓ (G.isRegular_flip hreg)
      (G.isCycleConformal_flip hconf) (G.hasConnectivity_flip hκ) hk4 hkℓ (G.isAtom_flip hatom)
      (fun a => by simpa [flipV] using hTA a)

end MixedAndOneSidedCuts

section MainResolutionTheorems
variable {n : Nat}

/-- **Non-Regular Generalization**:
Every cycle-conformal brace with `δ(G) ≥ 4` is `(δ(G) - 1)`-connected, and every minimum `(δ(G) - 1)`-cut
is strictly one-sided. Uses only Lean core axioms (without additional graph-theoretic axioms). -/
theorem theorem_nonregular_high_connectivity (G : BipGraph n) {δ : Nat}
    (hb : G.IsBrace) (hδ : 4 ≤ δ) (hmin : G.MinDegAtLeast δ) (hconf : G.IsCycleConformal) :
    (∀ T : V n → Prop, G.IsVertexCut T → δ - 1 ≤ cardV n T) ∧
    (∀ T : V n → Prop, G.IsVertexCut T → cardV n T = δ - 1 →
      (∀ a, ¬ T (.inl a)) ∨ (∀ b, ¬ T (.inr b))) := by
  have hlow : ∀ T : V n → Prop, G.IsVertexCut T → δ - 1 ≤ cardV n T := by
    intro T hTcut
    exact Classical.byContradiction fun hlt => by
      rcases G.exists_connectivity_of_cut (G.brace_four_connected_of_minDeg hb hδ hmin) hTcut with
        ⟨k, hk4, hkle, hκ⟩
      have hkδ : k + 2 ≤ δ := by omega
      rcases hκ.2 with ⟨Tk, _, hTkcut, hTkcard⟩
      by_cases h1side : (∀ a, ¬ Tk (.inl a)) ∨ (∀ b, ¬ Tk (.inr b))
      · exact G.theorem_no_onesided_cut_le_minDeg_sub_two hb hδ hmin hconf hκ hk4 hkδ hTkcut hTkcard h1side
      · have hTA : ∃ a, Tk (.inl a) := Classical.byContradiction fun h => h1side (Or.inl fun a ha => h ⟨a, ha⟩)
        have hTB : ∃ b, Tk (.inr b) := Classical.byContradiction fun h => h1side (Or.inr fun b hb => h ⟨b, hb⟩)
        exact G.theorem_no_mixed_cut_lt_minDeg hb hδ hmin hconf hκ hk4 (by omega) hTkcut hTkcard hTA hTB
  refine ⟨hlow, fun T hTcut hTcard => ?_⟩
  by_cases hδ4 : δ = 4
  · exfalso
    have h4 := G.brace_four_connected_of_minDeg hb hδ hmin T hTcut
    omega
  · have hk4 : 4 ≤ δ - 1 := by omega
    have hκ : G.HasConnectivity (δ - 1) := ⟨hlow, ⟨T, fun _ _ => trivial, hTcut, hTcard⟩⟩
    exact Classical.byContradiction fun hmix => by
      have hTA : ∃ a, T (.inl a) := Classical.byContradiction fun h => hmix (Or.inl fun a ha => h ⟨a, ha⟩)
      have hTB : ∃ b, T (.inr b) := Classical.byContradiction fun h => hmix (Or.inr fun b hb => h ⟨b, hb⟩)
      exact G.theorem_no_mixed_cut_lt_minDeg hb hδ hmin hconf hκ hk4 (by omega) hTcut hTcard hTA hTB

/-- **Low-Connectivity Elimination (`4 ≤ κ(G) ≤ ℓ - 1`)**:
No `ℓ`-regular (`ℓ ≥ 5`) cycle-conformal brace has `4 ≤ κ(G) ≤ ℓ - 1`.
Uses only Lean core axioms (without additional graph-theoretic axioms). -/
theorem theorem_kappa_lt_deg_impossible (G : BipGraph n) {ℓ k : Nat}
    (hb : G.IsBrace) (hℓ : 5 ≤ ℓ) (hreg : G.IsRegular ℓ) (hconf : G.IsCycleConformal)
    (hκ : G.HasConnectivity k) (hk4 : 4 ≤ k) (hkℓ : k + 1 ≤ ℓ) : False := by
  rcases G.exists_atom hκ with ⟨C1, T, hatom⟩
  have hTcut := hatom.1
  have hTcard := hatom.2.1
  by_cases h1side : (∀ a, ¬ T (.inl a)) ∨ (∀ b, ¬ T (.inr b))
  · exact G.theorem_no_onesided_cut_regular hb hℓ hreg hconf hκ hk4 hkℓ hatom h1side
  · have hTA : ∃ a, T (.inl a) := Classical.byContradiction fun h => h1side (Or.inl fun a ha => h ⟨a, ha⟩)
    have hTB : ∃ b, T (.inr b) := Classical.byContradiction fun h => h1side (Or.inr fun b hb => h ⟨b, hb⟩)
    exact G.theorem_no_mixed_cut_lt_minDeg hb (by omega) (G.isRegular_minDeg hreg)
      hconf hκ hk4 hkℓ hTcut hTcard hTA hTB

/-- **Base Case `ℓ = 2` (Trivial via Plummer)**:
Every `2`-regular brace is `K_{2,2}`. Uses only Lean core axioms. -/
theorem theorem_gorsky_kuske_two_regular (G : BipGraph n)
    (hb : G.IsBrace) (hreg : G.IsRegular 2) :
    G.IsCompleteBipartite ∧ n = 2 := by
  rcases hb.2 with ⟨rfl, hK⟩ | ⟨hn3, hext2⟩
  · exact ⟨hK, rfl⟩
  · exfalso
    let a0 : Fin n := ⟨0, by omega⟩
    have hexp := G.lemma_6_0_plummer_expansion (by omega : 1 ≤ 2) hb.1 (by omega) (by omega) hext2
      (fun a => a = a0) (by rw [cardFin_singleton]; omega) (by rw [cardFin_singleton]; omega)
    have hsub : cardFin n (fun b => ∃ a, a = a0 ∧ G.adjAB a b) = G.degA a0 :=
      cardFin_congr (fun b => ⟨fun ⟨a, ha, hadj⟩ => ha ▸ hadj, fun hadj => ⟨a0, rfl, hadj⟩⟩)
    have hdeg2 : G.degA a0 = 2 := by simpa [deg_inl] using hreg (.inl a0)
    rw [cardFin_singleton] at hexp
    omega

/-- **Complete Resolution for All Degrees `ℓ ≥ 4`**:
Every `ℓ`-regular cycle-conformal brace (`ℓ ≥ 4`) is complete bipartite `K_{ℓ,ℓ}` (with `n = ℓ`).
Uses `watkins_mesner_theorem_1` ONLY for the `κ(G) = ℓ` subcase. -/
theorem theorem_gorsky_kuske_all_ge_four (G : BipGraph n) {ℓ : Nat}
    (hb : G.IsBrace) (hℓ : 4 ≤ ℓ) (hreg : G.IsRegular ℓ) (hconf : G.IsCycleConformal) :
    G.IsCompleteBipartite ∧ n = ℓ := by
  have hK : G.IsCompleteBipartite := Classical.byContradiction fun hnotK => by
    rcases G.corollary_6_1_brace_connectivity_range hb hℓ hreg hnotK with ⟨k, hk4, hkℓ, hκ⟩
    by_cases hkeq : k = ℓ
    · subst hkeq; exact G.case1_kappa_eq_deg hb hℓ hreg hconf hκ hnotK
    · have hkℓ' : k + 1 ≤ ℓ := by omega
      have hℓ5 : 5 ≤ ℓ := by omega
      exact G.theorem_kappa_lt_deg_impossible hb hℓ5 hreg hconf hκ hk4 hkℓ'
  exact ⟨hK, G.isCompleteBipartite_order_eq hb hreg hK⟩

/-- **Complete Resolution for All `ℓ = 2` or `ℓ ≥ 4`** (`ℓ = 3` already settled by Gorsky–Kuske 2026). -/
theorem theorem_gorsky_kuske_all_except_three (G : BipGraph n) {ℓ : Nat}
    (hb : G.IsBrace) (hℓ : ℓ = 2 ∨ 4 ≤ ℓ) (hreg : G.IsRegular ℓ) (hconf : G.IsCycleConformal) :
    G.IsCompleteBipartite ∧ n = ℓ := by
  rcases hℓ with rfl | h4
  · exact G.theorem_gorsky_kuske_two_regular hb hreg
  · exact G.theorem_gorsky_kuske_all_ge_four hb h4 hreg hconf

end MainResolutionTheorems

end BipGraph
end GorskyKuske
