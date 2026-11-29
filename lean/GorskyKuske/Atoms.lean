/-
Copyright (c) 2026 Open Math Problems Contributors.
Theorem 6.3 (Atom Size, Atom Disjointness & Atom Deletion Connectivity Boost).

NOTE ON PRIOR ART:
Atoms of `k`-connected graphs were introduced by M. E. Watkins (J. Combin. Theory 8, 1970)
and W. Mader (Arch. Math. 22, 1971, 333-336), who proved atom disjointness for |A| > k/2;
vertex deletion inside atoms preserving connectivity κ(G - v) = k is classical via
Mader (1971) and Y. O. Hamidoune (Discrete Math. 32, 1980; JCTB 30, 1981).
Theorem 6.3 specializes these classical results to ℓ-regular bipartite graphs,
where bipartiteness directly yields the sharper lower bound |C₁| ≥ 2ℓ - k > k.
-/
import GorskyKuske.Plummer

namespace GorskyKuske

open Classical

namespace BipGraph

section Atoms
variable {n : Nat}

/-- An atom of a `k`-connected bipartite graph: a minimum-cardinality component across all `k`-cuts. -/
def IsAtom (G : BipGraph n) (k : Nat) (C1 T : V n → Prop) : Prop :=
  G.IsVertexCut T ∧ cardV n T = k ∧
  (∃ r : Nat, ∃ cd : G.ComponentDecomp (fun _ => True) T r, ∃ i : Fin r, C1 = cd.CompPiece i) ∧
  ∀ (T' : V n → Prop) (r' : Nat) (cd' : G.ComponentDecomp (fun _ => True) T' r') (i' : Fin r'),
    G.IsVertexCut T' → cardV n T' = k → cardV n C1 ≤ cardV n (cd'.CompPiece i')

/-- Existence of an atom whenever `G.HasConnectivity k`. -/
theorem exists_atom (G : BipGraph n) {k : Nat} (hκ : G.HasConnectivity k) :
    ∃ C1 T : V n → Prop, G.IsAtom k C1 T := by
  have hex_m : ∃ m : Nat, ∃ (T : V n → Prop) (r : Nat)
      (cd : G.ComponentDecomp (fun _ => True) T r) (i : Fin r),
      G.IsVertexCut T ∧ cardV n T = k ∧ cardV n (cd.CompPiece i) = m := by
    rcases hκ.2 with ⟨T, _, hTcut, hTcard⟩
    rcases G.exists_componentDecomp (fun _ => True) T with ⟨r, ⟨cd⟩⟩
    have hr2 := ComponentDecomp.two_le_of_cut G cd hTcut
    let i0 : Fin r := ⟨0, by omega⟩
    exact ⟨cardV n (cd.CompPiece i0), T, r, cd, i0, hTcut, hTcard, rfl⟩
  have hwell : ∀ m : Nat, (∃ (T : V n → Prop) (r : Nat)
      (cd : G.ComponentDecomp (fun _ => True) T r) (i : Fin r),
      G.IsVertexCut T ∧ cardV n T = k ∧ cardV n (cd.CompPiece i) = m) →
      ∃ C1 T : V n → Prop, G.IsAtom k C1 T := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      rintro ⟨T, r, cd, i, hTcut, hTcard, rfl⟩
      by_cases hex : ∃ (T' : V n → Prop) (r' : Nat)
          (cd' : G.ComponentDecomp (fun _ => True) T' r') (i' : Fin r'),
          G.IsVertexCut T' ∧ cardV n T' = k ∧ cardV n (cd'.CompPiece i') < cardV n (cd.CompPiece i)
      · rcases hex with ⟨T', r', cd', i', hT'cut, hT'card, hlt⟩
        exact ih (cardV n (cd'.CompPiece i')) hlt ⟨T', r', cd', i', hT'cut, hT'card, rfl⟩
      · refine ⟨cd.CompPiece i, T, hTcut, hTcard, ⟨r, cd, i, rfl⟩, ?_⟩
        intro T' r' cd' i' hT'cut hT'card
        exact Classical.byContradiction fun hlt => hex ⟨T', r', cd', i', hT'cut, hT'card, by omega⟩
  rcases hex_m with ⟨m, hm⟩
  exact hwell m hm

/-- **Theorem 6.3(1)**: In an `ℓ`-regular bipartite graph, EVERY connected component `K`
of ANY separating set `S` of size `≤ k < ℓ` meets both parts `A, B` and has
`|K| ≥ 2ℓ - |S| ≥ 2ℓ - k > k`. -/
theorem theorem_6_3_component_size_ge (G : BipGraph n) {ℓ k : Nat} {S : V n → Prop}
    (hreg : G.IsRegular ℓ) (hkl : cardV n S ≤ k) (hkl' : k + 1 ≤ ℓ)
    {r : Nat} (cd : G.ComponentDecomp (fun _ => True) S r) (i : Fin r) :
    2 * ℓ ≤ cardV n (cd.CompPiece i) + cardV n S ∧
    k + 1 ≤ cardV n (cd.CompPiece i) ∧
    (∃ a, cd.CompPiece i (.inl a)) ∧
    (∃ b, cd.CompPiece i (.inr b)) := by
  let K := cd.CompPiece i
  have hS_lt : cardV n S < ℓ := by omega
  have hex_both : (∃ a, K (.inl a)) ∧ (∃ b, K (.inr b)) := by
    rcases cd.piece_nonempty i with ⟨w, hw⟩
    cases w with
    | inl a =>
      have hdeg : cardFin n (fun b => G.adjAB a b) = ℓ := by
        simpa [deg_inl, degA] using hreg (.inl a)
      have hSB_le : cardFin n (fun b => S (.inr b)) ≤ cardV n S := by
        rw [cardV_eq_add]; omega
      have hb_ex : ∃ b, G.adjAB a b ∧ ¬ S (.inr b) := by
        exact Classical.byContradiction fun hnone => by
          have hsub : cardFin n (fun b => G.adjAB a b) ≤ cardFin n (fun b => S (.inr b)) := by
            apply cardFin_mono
            intro b hadj
            exact Classical.byContradiction fun hns => hnone ⟨b, hadj, hns⟩
          omega
      rcases hb_ex with ⟨b, hadj, hns⟩
      rcases cd.piece_closed i hw trivial ((G.adj_inl_inr a b).mpr hadj) with hS | hKb
      · exact False.elim (hns hS)
      · exact ⟨⟨a, hw⟩, ⟨b, hKb⟩⟩
    | inr b =>
      have hdeg : cardFin n (fun a => G.adjAB a b) = ℓ := by
        simpa [deg_inr, degB] using hreg (.inr b)
      have hSA_le : cardFin n (fun a => S (.inl a)) ≤ cardV n S := by
        rw [cardV_eq_add]; omega
      have ha_ex : ∃ a, G.adjAB a b ∧ ¬ S (.inl a) := by
        exact Classical.byContradiction fun hnone => by
          have hsub : cardFin n (fun a => G.adjAB a b) ≤ cardFin n (fun a => S (.inl a)) := by
            apply cardFin_mono
            intro a hadj
            exact Classical.byContradiction fun hns => hnone ⟨a, hadj, hns⟩
          omega
      rcases ha_ex with ⟨a, hadj, hns⟩
      rcases cd.piece_closed i hw trivial ((G.adj_inr_inl b a).mpr hadj) with hS | hKa
      · exact False.elim (hns hS)
      · exact ⟨⟨a, hKa⟩, ⟨b, hw⟩⟩
  rcases hex_both with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  have hdegA : cardFin n (fun y => G.adjAB a y) = ℓ := by
    simpa [deg_inl, degA] using hreg (.inl a)
  have hdegB : cardFin n (fun x => G.adjAB x b) = ℓ := by
    simpa [deg_inr, degB] using hreg (.inr b)
  have hleB : ℓ ≤ cardFin n (fun y => K (.inr y)) + cardFin n (fun y => S (.inr y)) := by
    have hsub : cardFin n (fun y => G.adjAB a y) ≤
        cardFin n (fun y => K (.inr y) ∨ S (.inr y)) := by
      apply cardFin_mono
      intro y hadj
      rcases cd.piece_closed i ha trivial ((G.adj_inl_inr a y).mpr hadj) with hS | hK
      · exact Or.inr hS
      · exact Or.inl hK
    have hdisj := cardFin_union_disjoint (P := fun y => K (.inr y)) (Q := fun y => S (.inr y))
      (fun y ⟨hK, hS⟩ => (G.compOf_subset hK).2 hS)
    omega
  have hleA : ℓ ≤ cardFin n (fun x => K (.inl x)) + cardFin n (fun x => S (.inl x)) := by
    have hsub : cardFin n (fun x => G.adjAB x b) ≤
        cardFin n (fun x => K (.inl x) ∨ S (.inl x)) := by
      apply cardFin_mono
      intro x hadj
      rcases cd.piece_closed i hb trivial ((G.adj_inr_inl b x).mpr hadj) with hS | hK
      · exact Or.inr hS
      · exact Or.inl hK
    have hdisj := cardFin_union_disjoint (P := fun x => K (.inl x)) (Q := fun x => S (.inl x))
      (fun x ⟨hK, hS⟩ => (G.compOf_subset hK).2 hS)
    omega
  have hKV := cardV_eq_add K
  have hSV := cardV_eq_add S
  dsimp only [K] at hleA hleB hKV ⊢
  exact ⟨by omega, by omega, ⟨a, ha⟩, ⟨b, hb⟩⟩

/-- Cross-cut invariant lemma: any walk avoiding `U := (T ∩ A) ∪ (T ∩ S) ∪ (S ∩ C)`
that starts in `C ∩ A` stays in `C ∩ A`. -/
theorem cut_cross_stay (G : BipGraph n) {C T A S : V n → Prop}
    (hC_closed : ∀ u v, C u → ¬ T v → G.adj u v → C v)
    (hA_closed : ∀ u v, A u → ¬ S v → G.adj u v → A v) :
    let U : V n → Prop := fun v => (T v ∧ A v) ∨ (T v ∧ S v) ∨ (S v ∧ C v)
    ∀ {x y : V n}, C x → A x → G.ReachIn (fun z => True ∧ ¬ U z) x y → C y ∧ A y := by
  intro U x y hxC hxA hr
  induction hr with
  | refl _ => exact ⟨hxC, hxA⟩
  | step hr' hz hadj ih =>
    rename_i u w
    rcases ih with ⟨huC, huA⟩
    have hnU := hz.2
    have hnT : ¬ T w := by
      intro hwT
      have hnS : ¬ S w := fun hwS => hnU (Or.inr (Or.inl ⟨hwT, hwS⟩))
      exact hnU (Or.inl ⟨hwT, hA_closed u w huA hnS hadj⟩)
    have hwC : C w := hC_closed u w huC hnT hadj
    have hnS : ¬ S w := fun hwS => hnU (Or.inr (Or.inr ⟨hwS, hwC⟩))
    exact ⟨hwC, hA_closed u w huA hnS hadj⟩

/-- Helper: partition identity `cardV (T ∩ A₁ ∨ T ∩ S ∨ S ∩ C₁) + cardV (T ∩ A₂ ∨ T ∩ S ∨ S ∩ C₂) = |T| + |S|`. -/
theorem submodular_cut_sum (n : Nat) {C1 C2 T A1 A2 S : V n → Prop}
    (hPartC : ∀ v, T v → A1 v ∨ A2 v ∨ S v)
    (hDisjA12 : ∀ v, ¬ (A1 v ∧ A2 v))
    (hDisjA1S : ∀ v, ¬ (A1 v ∧ S v))
    (hDisjA2S : ∀ v, ¬ (A2 v ∧ S v))
    (hPartS : ∀ v, S v → C1 v ∨ C2 v ∨ T v)
    (hDisjC12 : ∀ v, ¬ (C1 v ∧ C2 v))
    (hDisjC1T : ∀ v, ¬ (C1 v ∧ T v))
    (hDisjC2T : ∀ v, ¬ (C2 v ∧ T v)) :
    cardV n (fun v => (T v ∧ A1 v) ∨ (T v ∧ S v) ∨ (S v ∧ C1 v)) +
      cardV n (fun v => (T v ∧ A2 v) ∨ (T v ∧ S v) ∨ (S v ∧ C2 v)) =
    cardV n T + cardV n S := by
  let U1 : V n → Prop := fun v => (T v ∧ A1 v) ∨ (T v ∧ S v) ∨ (S v ∧ C1 v)
  let U2 : V n → Prop := fun v => (T v ∧ A2 v) ∨ (T v ∧ S v) ∨ (S v ∧ C2 v)
  have hU1 : cardV n U1 = cardV n (fun v => T v ∧ A1 v) +
      cardV n (fun v => T v ∧ S v) + cardV n (fun v => S v ∧ C1 v) := by
    have h1 := cardV_union_disjoint (P := fun v => T v ∧ A1 v)
      (Q := fun v => (T v ∧ S v) ∨ (S v ∧ C1 v)) (by
        rintro v ⟨⟨_, hA1⟩, ⟨_, hS⟩ | ⟨hS, _⟩⟩ <;> exact hDisjA1S v ⟨hA1, hS⟩)
    have h2 := cardV_union_disjoint (P := fun v => T v ∧ S v) (Q := fun v => S v ∧ C1 v)
      (fun v ⟨⟨hT, _⟩, ⟨_, hC1⟩⟩ => hDisjC1T v ⟨hC1, hT⟩)
    dsimp only [U1] at *
    omega
  have hU2 : cardV n U2 = cardV n (fun v => T v ∧ A2 v) +
      cardV n (fun v => T v ∧ S v) + cardV n (fun v => S v ∧ C2 v) := by
    have h1 := cardV_union_disjoint (P := fun v => T v ∧ A2 v)
      (Q := fun v => (T v ∧ S v) ∨ (S v ∧ C2 v)) (by
        rintro v ⟨⟨_, hA2⟩, ⟨_, hS⟩ | ⟨hS, _⟩⟩ <;> exact hDisjA2S v ⟨hA2, hS⟩)
    have h2 := cardV_union_disjoint (P := fun v => T v ∧ S v) (Q := fun v => S v ∧ C2 v)
      (fun v ⟨⟨hT, _⟩, ⟨_, hC2⟩⟩ => hDisjC2T v ⟨hC2, hT⟩)
    dsimp only [U2] at *
    omega
  have hT_eq : cardV n T = cardV n (fun v => T v ∧ A1 v) +
      cardV n (fun v => T v ∧ A2 v) + cardV n (fun v => T v ∧ S v) := by
    have hc : cardV n T = cardV n (fun v => (T v ∧ A1 v) ∨ (T v ∧ A2 v) ∨ (T v ∧ S v)) := by
      apply cardV_congr; intro v
      constructor
      · intro hT; rcases hPartC v hT with h | h | h
        · exact Or.inl ⟨hT, h⟩
        · exact Or.inr (Or.inl ⟨hT, h⟩)
        · exact Or.inr (Or.inr ⟨hT, h⟩)
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have h1 := cardV_union_disjoint (P := fun v => T v ∧ A1 v)
      (Q := fun v => (T v ∧ A2 v) ∨ (T v ∧ S v)) (by
        rintro v ⟨⟨_, hA1⟩, ⟨_, hA2⟩ | ⟨_, hS⟩⟩
        · exact hDisjA12 v ⟨hA1, hA2⟩
        · exact hDisjA1S v ⟨hA1, hS⟩)
    have h2 := cardV_union_disjoint (P := fun v => T v ∧ A2 v) (Q := fun v => T v ∧ S v)
      (fun v ⟨⟨_, hA2⟩, ⟨_, hS⟩⟩ => hDisjA2S v ⟨hA2, hS⟩)
    omega
  have hS_eq : cardV n S = cardV n (fun v => S v ∧ C1 v) +
      cardV n (fun v => S v ∧ C2 v) + cardV n (fun v => T v ∧ S v) := by
    have hc : cardV n S = cardV n (fun v => (S v ∧ C1 v) ∨ (S v ∧ C2 v) ∨ (T v ∧ S v)) := by
      apply cardV_congr; intro v
      constructor
      · intro hS; rcases hPartS v hS with h | h | h
        · exact Or.inl ⟨hS, h⟩
        · exact Or.inr (Or.inl ⟨hS, h⟩)
        · exact Or.inr (Or.inr ⟨h, hS⟩)
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩) <;> exact h
    have h1 := cardV_union_disjoint (P := fun v => S v ∧ C1 v)
      (Q := fun v => (S v ∧ C2 v) ∨ (T v ∧ S v)) (by
        rintro v ⟨⟨_, hC1⟩, ⟨_, hC2⟩ | ⟨hT, _⟩⟩
        · exact hDisjC12 v ⟨hC1, hC2⟩
        · exact hDisjC1T v ⟨hC1, hT⟩)
    have h2 := cardV_union_disjoint (P := fun v => S v ∧ C2 v) (Q := fun v => T v ∧ S v)
      (fun v ⟨⟨_, hC2⟩, ⟨hT, _⟩⟩ => hDisjC2T v ⟨hC2, hT⟩)
    omega
  dsimp only [U1, U2] at hU1 hU2
  omega

/-- **Theorem 6.3(2) (Watkins 1970 / Mader 1971 Atom Disjointness)**:
No `k`-cut `S` intersects an atom `C₁` in an `ℓ`-regular bipartite graph with `1 ≤ k < ℓ`. -/
theorem theorem_6_3_atom_disjoint (G : BipGraph n) {ℓ k : Nat} {C1 T : V n → Prop}
    (hreg : G.IsRegular ℓ) (hκ : G.HasConnectivity k) (_hk1 : 1 ≤ k) (hkℓ : k + 1 ≤ ℓ)
    (hatom : G.IsAtom k C1 T) :
    ∀ S : V n → Prop, G.IsVertexCut S → cardV n S = k → ∀ v, C1 v → ¬ S v := by
  intro S hScut hScard v hvC1 hvS
  rcases hatom with ⟨hTcut, hTcard, ⟨rT, cdT, iT, rfl⟩, hmin⟩
  let C1' := cdT.CompPiece iT
  let C2 : V n → Prop := fun x => ¬ T x ∧ ¬ C1' x
  have hC1_ge := (G.theorem_6_3_component_size_ge hreg (Nat.le_of_eq hTcard) hkℓ cdT iT).2.1
  have hrT2 : 2 ≤ rT := ComponentDecomp.two_le_of_cut G cdT hTcut
  have hjT_ex : ∃ jT : Fin rT, jT ≠ iT := by
    by_cases h0 : iT.1 = 0
    · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
      have hv : (1 : Nat) = iT.1 := congrArg Fin.val h; omega
    · refine ⟨⟨0, by omega⟩, fun h => ?_⟩
      have hv : (0 : Nat) = iT.1 := congrArg Fin.val h; omega
  rcases hjT_ex with ⟨jT, hjT_ne⟩
  have hC2_sub : ∀ x, cdT.CompPiece jT x → C2 x := fun x hx =>
    ⟨(G.compOf_subset hx).2, fun hc1 => hjT_ne (cdT.piece_disjoint hx hc1)⟩
  have hC2_ge : k + 1 ≤ cardV n C2 := by
    have h1 := (G.theorem_6_3_component_size_ge hreg (Nat.le_of_eq hTcard) hkℓ cdT jT).2.1
    have h2 := cardV_mono hC2_sub
    omega
  rcases G.exists_componentDecomp (fun _ => True) S with ⟨rS, ⟨cdS⟩⟩
  have hrS2 : 2 ≤ rS := ComponentDecomp.two_le_of_cut G cdS hScut
  let iS0 : Fin rS := ⟨0, by omega⟩
  let iS1 : Fin rS := ⟨1, by omega⟩
  have hiS_ne : iS0 ≠ iS1 := fun h => by
    have hv : (0 : Nat) = 1 := congrArg Fin.val h; omega
  let A1 := cdS.CompPiece iS0
  let A2 : V n → Prop := fun x => ¬ S x ∧ ¬ A1 x
  have hA1_ge := (G.theorem_6_3_component_size_ge hreg (Nat.le_of_eq hScard) hkℓ cdS iS0).2.1
  have hA2_sub : ∀ x, cdS.CompPiece iS1 x → A2 x := fun x hx =>
    ⟨(G.compOf_subset hx).2, fun ha1 => hiS_ne (cdS.piece_disjoint hx ha1).symm⟩
  have hA2_ge : k + 1 ≤ cardV n A2 := by
    have h1 := (G.theorem_6_3_component_size_ge hreg (Nat.le_of_eq hScard) hkℓ cdS iS1).2.1
    have h2 := cardV_mono hA2_sub
    omega
  have hC1_cl : ∀ u w, C1' u → ¬ T w → G.adj u w → C1' w := fun u w hu hnT hadj => by
    rcases cdT.piece_closed iT hu trivial hadj with hT | hC
    · exact False.elim (hnT hT)
    · exact hC
  have hC2_cl : ∀ u w, C2 u → ¬ T w → G.adj u w → C2 w := fun u w ⟨hnTu, hnC1u⟩ hnTw hadj =>
    ⟨hnTw, fun hwC1 => hnC1u (hC1_cl w u hwC1 hnTu (G.adj_symm hadj))⟩
  have hA1_cl : ∀ u w, A1 u → ¬ S w → G.adj u w → A1 w := fun u w hu hnS hadj => by
    rcases cdS.piece_closed iS0 hu trivial hadj with hS | hA
    · exact False.elim (hnS hS)
    · exact hA
  have hA2_cl : ∀ u w, A2 u → ¬ S w → G.adj u w → A2 w := fun u w ⟨hnSu, hnA1u⟩ hnSw hadj =>
    ⟨hnSw, fun hwA1 => hnA1u (hA1_cl w u hwA1 hnSu (G.adj_symm hadj))⟩
  have hPartC : ∀ x, T x → A1 x ∨ A2 x ∨ S x := by
    intro x _
    by_cases hS : S x
    · exact Or.inr (Or.inr hS)
    · by_cases hA : A1 x
      · exact Or.inl hA
      · exact Or.inr (Or.inl ⟨hS, hA⟩)
  have hPartS : ∀ x, S x → C1' x ∨ C2 x ∨ T x := by
    intro x _
    by_cases hT : T x
    · exact Or.inr (Or.inr hT)
    · by_cases hC : C1' x
      · exact Or.inl hC
      · exact Or.inr (Or.inl ⟨hT, hC⟩)
  have hDisjA12 : ∀ x, ¬ (A1 x ∧ A2 x) := fun _ ⟨h1, h2⟩ => h2.2 h1
  have hDisjA1S : ∀ x, ¬ (A1 x ∧ S x) := fun _ ⟨h1, h2⟩ => (G.compOf_subset h1).2 h2
  have hDisjA2S : ∀ x, ¬ (A2 x ∧ S x) := fun _ ⟨h2, hS⟩ => h2.1 hS
  have hDisjC12 : ∀ x, ¬ (C1' x ∧ C2 x) := fun _ ⟨h1, h2⟩ => h2.2 h1
  have hDisjC1T : ∀ x, ¬ (C1' x ∧ T x) := fun _ ⟨h1, h2⟩ => (G.compOf_subset h1).2 h2
  have hDisjC2T : ∀ x, ¬ (C2 x ∧ T x) := fun _ ⟨h2, hT⟩ => h2.1 hT
  have hkill_pair : ∀ (A Q : V n → Prop),
      (∀ u w, A u → ¬ S w → G.adj u w → A w) →
      (∀ u w, Q u → ¬ S w → G.adj u w → Q w) →
      (∀ x, ¬ (A x ∧ Q x)) →
      (∀ x, A x → ¬ S x) →
      (∀ x, Q x → ¬ S x) →
      cardV n (fun x => (T x ∧ A x) ∨ (T x ∧ S x) ∨ (S x ∧ C1' x)) +
        cardV n (fun x => (T x ∧ Q x) ∨ (T x ∧ S x) ∨ (S x ∧ C2 x)) = 2 * k →
      ¬ ((∃ x, C1' x ∧ A x) ∧ (∃ y, C2 y ∧ Q y)) := by
    intro A Q hAcl hQcl hDisjAQ hAnS hQnS hsum ⟨⟨x, hxC1, hxA⟩, ⟨y, hyC2, hyQ⟩⟩
    let U1 : V n → Prop := fun z => (T z ∧ A z) ∨ (T z ∧ S z) ∨ (S z ∧ C1' z)
    let U2 : V n → Prop := fun z => (T z ∧ Q z) ∨ (T z ∧ S z) ∨ (S z ∧ C2 z)
    have hnxU1 : ¬ U1 x := by
      rintro (⟨hxT, _⟩ | ⟨hxT, _⟩ | ⟨hxS, _⟩)
      · exact hDisjC1T x ⟨hxC1, hxT⟩
      · exact hDisjC1T x ⟨hxC1, hxT⟩
      · exact hAnS x hxA hxS
    have hnyU1 : ¬ U1 y := by
      rintro (⟨hyT, _⟩ | ⟨hyT, _⟩ | ⟨_, hyC1⟩)
      · exact hDisjC2T y ⟨hyC2, hyT⟩
      · exact hDisjC2T y ⟨hyC2, hyT⟩
      · exact hDisjC12 y ⟨hyC1, hyC2⟩
    have hnyU2 : ¬ U2 y := by
      rintro (⟨hyT, _⟩ | ⟨hyT, _⟩ | ⟨hyS, _⟩)
      · exact hDisjC2T y ⟨hyC2, hyT⟩
      · exact hDisjC2T y ⟨hyC2, hyT⟩
      · exact hQnS y hyQ hyS
    have hnxU2 : ¬ U2 x := by
      rintro (⟨hxT, _⟩ | ⟨hxT, _⟩ | ⟨_, hxC2⟩)
      · exact hDisjC1T x ⟨hxC1, hxT⟩
      · exact hDisjC1T x ⟨hxC1, hxT⟩
      · exact hDisjC12 x ⟨hxC1, hxC2⟩
    have hU1_cut : G.IsVertexCut U1 := by
      refine ⟨x, y, trivial, hnxU1, trivial, hnyU1, ?_⟩
      intro hr
      have hc := G.cut_cross_stay hC1_cl hAcl hxC1 hxA hr
      exact hDisjC12 y ⟨hc.1, hyC2⟩
    have hU2_cut : G.IsVertexCut U2 := by
      refine ⟨y, x, trivial, hnyU2, trivial, hnxU2, ?_⟩
      intro hr
      have hc := G.cut_cross_stay hC2_cl hQcl hyC2 hyQ hr
      exact hDisjC12 x ⟨hxC1, hc.1⟩
    have h1 := hκ.1 U1 hU1_cut
    have h2 := hκ.1 U2 hU2_cut
    dsimp only [U1, U2] at hsum h1 h2
    have hU1_card : cardV n U1 = k := by
      change cardV n (fun z => (T z ∧ A z) ∨ (T z ∧ S z) ∨ (S z ∧ C1' z)) = k
      omega
    rcases G.exists_componentDecomp (fun _ => True) U1 with ⟨rU, ⟨cdU⟩⟩
    rcases cdU.cover x ⟨trivial, hnxU1⟩ with ⟨iU, hiU⟩
    have hsubC1 : ∀ z, cdU.CompPiece iU z → C1' z := fun z hz =>
      (G.cut_cross_stay hC1_cl hAcl hxC1 hxA
        (G.reachIn_trans (G.compOf_symm hiU) hz)).1
    have hstrict : cardV n (cdU.CompPiece iU) < cardV n C1' := by
      apply cardV_strict_mono hsubC1
      refine ⟨v, fun hvU => (G.compOf_subset hvU).2 (Or.inr (Or.inr ⟨hvS, hvC1⟩)), hvC1⟩
    have hmin_le := hmin U1 rU cdU iU hU1_cut hU1_card
    change cardV n C1' ≤ cardV n (cdU.CompPiece iU) at hmin_le
    omega
  have hsum11 := submodular_cut_sum n hPartC hDisjA12 hDisjA1S hDisjA2S hPartS hDisjC12 hDisjC1T hDisjC2T
  have hsum11' : cardV n (fun x => (T x ∧ A1 x) ∨ (T x ∧ S x) ∨ (S x ∧ C1' x)) +
      cardV n (fun x => (T x ∧ A2 x) ∨ (T x ∧ S x) ∨ (S x ∧ C2 x)) = 2 * k := by
    have h1 := hsum11; rw [hTcard, hScard] at h1; omega
  have hPartC' : ∀ x, T x → A2 x ∨ A1 x ∨ S x := fun x hx => by
    rcases hPartC x hx with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  have hsum12 := submodular_cut_sum n hPartC' (fun x ⟨h2, h1⟩ => hDisjA12 x ⟨h1, h2⟩)
    hDisjA2S hDisjA1S hPartS hDisjC12 hDisjC1T hDisjC2T
  have hsum12' : cardV n (fun x => (T x ∧ A2 x) ∨ (T x ∧ S x) ∨ (S x ∧ C1' x)) +
      cardV n (fun x => (T x ∧ A1 x) ∨ (T x ∧ S x) ∨ (S x ∧ C2 x)) = 2 * k := by
    have h2 := hsum12; rw [hTcard, hScard] at h2; omega
  have hc1_meet : ∃ x, C1' x ∧ (A1 x ∨ A2 x) := by
    exact Classical.byContradiction fun hnone => by
      have hsub : ∀ x, C1' x → S x := fun x hx =>
        Classical.byContradiction fun hns => by
          by_cases ha1 : A1 x
          · exact hnone ⟨x, hx, Or.inl ha1⟩
          · exact hnone ⟨x, hx, Or.inr ⟨hns, ha1⟩⟩
      have hle := cardV_mono hsub
      dsimp only [C1'] at hle
      omega
  have hc2_meet : ∃ y, C2 y ∧ (A1 y ∨ A2 y) := by
    exact Classical.byContradiction fun hnone => by
      have hsub : ∀ y, C2 y → S y := fun y hy =>
        Classical.byContradiction fun hns => by
          by_cases ha1 : A1 y
          · exact hnone ⟨y, hy, Or.inl ha1⟩
          · exact hnone ⟨y, hy, Or.inr ⟨hns, ha1⟩⟩
      have hle := cardV_mono hsub
      omega
  rcases hc1_meet with ⟨x1, hx1C, hx1A | hx1A⟩
  · have hnC2A2 : ¬ ∃ y, C2 y ∧ A2 y := fun h2 =>
      hkill_pair A1 A2 hA1_cl hA2_cl hDisjA12
        (fun x hx1 hxS => hDisjA1S x ⟨hx1, hxS⟩)
        (fun x hx2 hxS => hDisjA2S x ⟨hx2, hxS⟩) hsum11' ⟨⟨x1, hx1C, hx1A⟩, h2⟩
    rcases hc2_meet with ⟨y2, hy2C, hy2A | hy2A⟩
    · have hnC1A2 : ¬ ∃ x, C1' x ∧ A2 x := fun h1 =>
        hkill_pair A2 A1 hA2_cl hA1_cl (fun x ⟨h2, h1'⟩ => hDisjA12 x ⟨h1', h2⟩)
          (fun x hx2 hxS => hDisjA2S x ⟨hx2, hxS⟩)
          (fun x hx1 hxS => hDisjA1S x ⟨hx1, hxS⟩) hsum12' ⟨h1, ⟨y2, hy2C, hy2A⟩⟩
      have hA2_sub_T : ∀ z, A2 z → T z := fun z hz =>
        Classical.byContradiction fun hnT => by
          by_cases hc1 : C1' z
          · exact hnC1A2 ⟨z, hc1, hz⟩
          · exact hnC2A2 ⟨z, ⟨hnT, hc1⟩, hz⟩
      have hle := cardV_mono hA2_sub_T
      omega
    · exact hnC2A2 ⟨y2, hy2C, hy2A⟩
  · have hnC2A1 : ¬ ∃ y, C2 y ∧ A1 y := fun h2 =>
      hkill_pair A2 A1 hA2_cl hA1_cl (fun x ⟨h2', h1'⟩ => hDisjA12 x ⟨h1', h2'⟩)
        (fun x hx2 hxS => hDisjA2S x ⟨hx2, hxS⟩)
        (fun x hx1 hxS => hDisjA1S x ⟨hx1, hxS⟩) hsum12' ⟨⟨x1, hx1C, hx1A⟩, h2⟩
    rcases hc2_meet with ⟨y2, hy2C, hy2A | hy2A⟩
    · exact hnC2A1 ⟨y2, hy2C, hy2A⟩
    · have hnC1A1 : ¬ ∃ x, C1' x ∧ A1 x := fun h1 =>
        hkill_pair A1 A2 hA1_cl hA2_cl hDisjA12
          (fun x hx1 hxS => hDisjA1S x ⟨hx1, hxS⟩)
          (fun x hx2 hxS => hDisjA2S x ⟨hx2, hxS⟩) hsum11' ⟨h1, ⟨y2, hy2C, hy2A⟩⟩
      have hA1_sub_T : ∀ z, A1 z → T z := fun z hz =>
        Classical.byContradiction fun hnT => by
          by_cases hc1 : C1' z
          · exact hnC1A1 ⟨z, hc1, hz⟩
          · exact hnC2A1 ⟨z, ⟨hnT, hc1⟩, hz⟩
      have hle := cardV_mono hA1_sub_T
      dsimp only [A1] at hle
      omega

/-- **Theorem 6.3(3) (Mader 1971 / Hamidoune 1980–1981 Atom Deletion Connectivity Boost)**:
Deleting any vertex `v` from an atom `C₁` of a `k`-connected `ℓ`-regular bipartite graph (`1 ≤ k < ℓ`)
preserves exact connectivity: `κ(G - v) = k`. -/
theorem theorem_6_3_atom_deletion_connectivity (G : BipGraph n) {ℓ k : Nat} {C1 T : V n → Prop}
    (hreg : G.IsRegular ℓ) (hκ : G.HasConnectivity k) (hk1 : 1 ≤ k) (hkℓ : k + 1 ≤ ℓ)
    (hatom : G.IsAtom k C1 T) {v : V n} (hv : C1 v) :
    G.HasConnectivityIn (fun x => x ≠ v) k := by
  have hatom_copy := hatom
  rcases hatom with ⟨hTcut, hTcard, ⟨rT, cdT, iT, hC1_eq⟩, _⟩
  have hC1_ge := (G.theorem_6_3_component_size_ge hreg (Nat.le_of_eq hTcard) hkℓ cdT iT).2.1
  have hv_piece : cdT.CompPiece iT v := hC1_eq ▸ hv
  have hv_not_T : ¬ T v := (G.compOf_subset hv_piece).2
  have hT_sub : ∀ x, T x → x ≠ v := fun x hx heq => hv_not_T (heq ▸ hx)
  constructor
  · intro U hUcut
    let U' : V n → Prop := fun x => U x ∨ x = v
    have hU'cut : G.IsVertexCut U' := by
      rcases hUcut with ⟨x, y, hxv, hnxU, hyv, hnyU, hnreach⟩
      refine ⟨x, y, trivial, fun h => h.elim hnxU hxv, trivial, fun h => h.elim hnyU hyv, ?_⟩
      intro hr
      apply hnreach
      exact G.reachIn_mono (fun z ⟨_, hnz⟩ => ⟨fun h => hnz (Or.inr h), fun hu => hnz (Or.inl hu)⟩) hr
    have hk_le := hκ.1 U' hU'cut
    have hU'_le : cardV n U' ≤ cardV n U + 1 := by
      have hu := cardV_union_add_inter U (fun x => x = v)
      have h1 := cardV_singleton v
      have : cardV n U' = cardV n (fun x => U x ∨ x = v) := rfl
      omega
    exact Classical.byContradiction fun hlt => by
      have hU'_eq : cardV n U' = k := by omega
      exact G.theorem_6_3_atom_disjoint hreg hκ hk1 hkℓ hatom_copy U' hU'cut hU'_eq v hv (Or.inr rfl)
  · refine ⟨T, hT_sub, ?_, hTcard⟩
    have hw_ex : ∃ w, cdT.CompPiece iT w ∧ w ≠ v := by
      apply cardV_pos_witness_ne (by omega : 2 ≤ cardV n (cdT.CompPiece iT)) v
    rcases hw_ex with ⟨w, hw_piece, hwv⟩
    have hrT2 : 2 ≤ rT := ComponentDecomp.two_le_of_cut G cdT hTcut
    have hjT_ex : ∃ jT : Fin rT, jT ≠ iT := by
      by_cases h0 : iT.1 = 0
      · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
        have hv' : (1 : Nat) = iT.1 := congrArg Fin.val h; omega
      · refine ⟨⟨0, by omega⟩, fun h => ?_⟩
        have hv' : (0 : Nat) = iT.1 := congrArg Fin.val h; omega
    rcases hjT_ex with ⟨jT, hjT_ne⟩
    let u := cdT.reps jT
    have hu_not_T : ¬ T u := (cdT.mem jT).2
    have hu_not_iT : ¬ cdT.CompPiece iT u := fun hc => hjT_ne (cdT.disjoint jT iT (G.compOf_symm hc))
    have huv : u ≠ v := fun heq => hu_not_iT (heq ▸ hv_piece)
    refine ⟨w, u, hwv, (G.compOf_subset hw_piece).2, huv, hu_not_T, ?_⟩
    intro hr
    have hr' : G.ReachIn (fun z => True ∧ ¬ T z) w u :=
      G.reachIn_mono (fun z hz => ⟨trivial, hz.2⟩) hr
    have hu_in_iT : cdT.CompPiece iT u := G.compOf_trans hw_piece hr'
    exact hu_not_iT hu_in_iT

end Atoms
end BipGraph
end GorskyKuske
