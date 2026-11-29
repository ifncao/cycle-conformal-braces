import GorskyKuske.CutBounds

/-!
# Minimum-Degree Atoms, Boundary Expansion, and the Exact Partition Lemma

All results in this module rely only on Lean core axioms (without additional graph-theoretic axioms,
`[propext, Classical.choice, Quot.sound]`):
1. `brace_four_connected_of_minDeg`: every cycle-not-needed brace with `δ(G) ≥ 4` is 4-connected.
2. `component_size_ge_of_minDeg`, `minDeg_n_ge_deg_plus_one`, `closed_piece_bounds_of_minDeg`:
   minimum-degree generalizations of component lower bounds, part bounds, and Plummer `+2` inequalities.
3. `strong_atom_boundary_expansion` and `boundary_expansion_ge_of_kappa`:
   for an atom `(C1, T)` with `k + 1 ≤ |C1|`, every nonempty `Y ⊆ T` has `|N_{C1}(Y)| ≥ |Y| + 1`.
4. `exact_partition_lemma_gen`: quadratic potential maximization partitioning a `k`-cut `T = M1 ⊔ M2`
   (covering both `k + 1 ≤ δ` and the sharpened `k + 2 ≤ δ` case).
-/

namespace GorskyKuske

open Classical

namespace BipGraph

section MinDegComponents
variable {n : Nat}

/-- Every connected brace with `δ(G) ≥ 4` is `4`-connected. -/
theorem brace_four_connected_of_minDeg (G : BipGraph n) {δ : Nat}
    (hb : G.IsBrace) (hδ : 4 ≤ δ) (hmin : G.MinDegAtLeast δ) :
    ∀ T : V n → Prop, G.IsVertexCut T → 4 ≤ cardV n T := by
  have hn4 : 4 ≤ n := by
    rcases hb.1.1 with ⟨v0, _⟩
    have hv := hmin v0
    have hvn := G.deg_le_n v0
    omega
  have hext2 : G.IsMExtendable 2 := G.isBrace_two_extendable_of_n_ge_three hb (by omega)
  exact G.theorem_6_1_connectivity_lifting (by omega : 1 ≤ 2) hb.1 hext2
    (fun v => by have := hmin v; omega)

/-- Minimum-degree generalization of `theorem_6_3_component_size_ge`:
every component `K` of any separator `S` with `|S| ≤ k < δ` meets both parts `A, B`
and satisfies `2δ ≤ |K| + |S|` and `k + 1 ≤ |K|`. -/
theorem component_size_ge_of_minDeg (G : BipGraph n) {δ k : Nat} {S : V n → Prop}
    (hmin : G.MinDegAtLeast δ) (hkl : cardV n S ≤ k) (hkδ : k + 1 ≤ δ)
    {r : Nat} (cd : G.ComponentDecomp (fun _ => True) S r) (i : Fin r) :
    2 * δ ≤ cardV n (cd.CompPiece i) + cardV n S ∧
    k + 1 ≤ cardV n (cd.CompPiece i) ∧
    (∃ a, cd.CompPiece i (.inl a)) ∧
    (∃ b, cd.CompPiece i (.inr b)) := by
  let K := cd.CompPiece i
  have hS_lt : cardV n S < δ := by omega
  have hex_both : (∃ a, K (.inl a)) ∧ (∃ b, K (.inr b)) := by
    rcases cd.piece_nonempty i with ⟨w, hw⟩
    cases w with
    | inl a =>
      have hdeg : δ ≤ cardFin n (fun b => G.adjAB a b) := by
        simpa [deg_inl, degA] using hmin (.inl a)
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
      have hdeg : δ ≤ cardFin n (fun a => G.adjAB a b) := by
        simpa [deg_inr, degB] using hmin (.inr b)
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
  have hdegA : δ ≤ cardFin n (fun y => G.adjAB a y) := by
    simpa [deg_inl, degA] using hmin (.inl a)
  have hdegB : δ ≤ cardFin n (fun x => G.adjAB x b) := by
    simpa [deg_inr, degB] using hmin (.inr b)
  have hleB : δ ≤ cardFin n (fun y => K (.inr y)) + cardFin n (fun y => S (.inr y)) := by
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
  have hleA : δ ≤ cardFin n (fun x => K (.inl x)) + cardFin n (fun x => S (.inl x)) := by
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

/-- If `G.HasConnectivity k` and `k + 1 ≤ δ` with `δ(G) ≥ δ`, then `δ + 1 ≤ n`. -/
theorem minDeg_n_ge_deg_plus_one (G : BipGraph n) {δ k : Nat}
    (hmin : G.MinDegAtLeast δ) (hκ : G.HasConnectivity k) (hkδ : k + 1 ≤ δ) :
    δ + 1 ≤ n := by
  rcases hκ.2 with ⟨T₀, _, hT₀cut, hT₀card⟩
  rcases G.exists_componentDecomp (fun _ => True) T₀ with ⟨r₀, ⟨cd₀⟩⟩
  have hr₀ : 2 ≤ r₀ := ComponentDecomp.two_le_of_cut G cd₀ hT₀cut
  let i0 : Fin r₀ := ⟨0, by omega⟩
  let i1 : Fin r₀ := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := fun h => by have : (0 : Nat) = 1 := congrArg Fin.val h; omega
  rcases (G.component_size_ge_of_minDeg hmin (Nat.le_of_eq hT₀card) hkδ cd₀ i0).2.2.2 with ⟨b₀, hb₀⟩
  rcases (G.component_size_ge_of_minDeg hmin (Nat.le_of_eq hT₀card) hkδ cd₀ i1).2.2.1 with ⟨a₁, ha₁⟩
  have hnot_adj : ¬ G.adjAB a₁ b₀ := by
    intro hadj
    rcases cd₀.piece_closed i1 ha₁ trivial ((G.adj_inl_inr a₁ b₀).mpr hadj) with hT | hD1
    · exact (G.compOf_subset hb₀).2 hT
    · exact hi01 (cd₀.piece_disjoint hb₀ hD1)
  have hlt : cardFin n (fun a => G.adjAB a b₀) < cardFin n (fun _ : Fin n => True) :=
    cardFin_strict_mono (fun _ _ => trivial) ⟨a₁, hnot_adj, trivial⟩
  have hdeg : δ ≤ cardFin n (fun a => G.adjAB a b₀) := by
    simpa [deg_inr, degB] using hmin (.inr b₀)
  have htrue : cardFin n (fun _ : Fin n => True) = n := cardFin_true n
  omega

/-- General structural bounds for any nonempty closed union-of-components `D` separated
from a nonempty `D_other` by a cut `T` of size `|T| ≤ k < δ` in a brace with `δ(G) ≥ δ ≥ 4`.
Applies seamlessly to both a single atom `C1` and its complement `C2 = V \ (C1 ∪ T)`. -/
theorem closed_piece_bounds_of_minDeg (G : BipGraph n) {δ k : Nat}
    {D D_other T : V n → Prop}
    (hb : G.IsBrace) (hδ : 4 ≤ δ) (hmin : G.MinDegAtLeast δ)
    (hTle : cardV n T ≤ k) (hkδ : k + 1 ≤ δ)
    (hDisj_DT : ∀ v, ¬ (D v ∧ T v))
    (hDisj_DO : ∀ v, ¬ (D v ∧ D_other v))
    (_hDisj_OT : ∀ v, ¬ (D_other v ∧ T v))
    (hPart : ∀ v, D v ∨ D_other v ∨ T v)
    (hNoEdge : ∀ u v, D u → D_other v → ¬ G.adj u v)
    (hD_ne : ∃ w, D w) (hDO_ne : ∃ w, D_other w) :
    δ + 1 ≤ n ∧
    3 ≤ cardFin n (fun a => D (.inl a)) ∧
    3 ≤ cardFin n (fun b => D (.inr b)) ∧
    cardFin n (fun a => D (.inl a)) + δ ≤ n ∧
    cardFin n (fun b => D (.inr b)) + δ ≤ n ∧
    cardFin n (fun a => D (.inl a)) + 2 ≤
      cardFin n (fun b => D (.inr b)) + cardFin n (fun b => T (.inr b)) ∧
    cardFin n (fun b => D (.inr b)) + 2 ≤
      cardFin n (fun a => D (.inl a)) + cardFin n (fun a => T (.inl a)) ∧
    2 * δ ≤ cardV n D + cardV n T ∧
    k + 2 ≤ cardV n D := by
  have hD_both : (∃ a, D (.inl a)) ∧ (∃ b, D (.inr b)) := by
    rcases hD_ne with ⟨w, hw⟩
    have hnb_T : cardFin n (fun b => T (.inr b)) ≤ cardV n T := by rw [cardV_eq_add]; omega
    have hna_T : cardFin n (fun a => T (.inl a)) ≤ cardV n T := by rw [cardV_eq_add]; omega
    cases w with
    | inl a =>
      have hdeg : δ ≤ cardFin n (fun b => G.adjAB a b) := by
        simpa [deg_inl, degA] using hmin (.inl a)
      have hb_ex : ∃ b, G.adjAB a b ∧ ¬ T (.inr b) := Classical.byContradiction fun hnone => by
        have hsub : cardFin n (fun b => G.adjAB a b) ≤ cardFin n (fun b => T (.inr b)) :=
          cardFin_mono (fun b hadj => Classical.byContradiction fun hnT => hnone ⟨b, hadj, hnT⟩)
        omega
      rcases hb_ex with ⟨b, hadj, hnT⟩
      rcases hPart (.inr b) with hDb | hOb | hTb
      · exact ⟨⟨a, hw⟩, ⟨b, hDb⟩⟩
      · exact False.elim (hNoEdge (.inl a) (.inr b) hw hOb ((G.adj_inl_inr a b).mpr hadj))
      · exact False.elim (hnT hTb)
    | inr b =>
      have hdeg : δ ≤ cardFin n (fun a => G.adjAB a b) := by
        simpa [deg_inr, degB] using hmin (.inr b)
      have ha_ex : ∃ a, G.adjAB a b ∧ ¬ T (.inl a) := Classical.byContradiction fun hnone => by
        have hsub : cardFin n (fun a => G.adjAB a b) ≤ cardFin n (fun a => T (.inl a)) :=
          cardFin_mono (fun a hadj => Classical.byContradiction fun hnT => hnone ⟨a, hadj, hnT⟩)
        omega
      rcases ha_ex with ⟨a, hadj, hnT⟩
      rcases hPart (.inl a) with hDa | hOa | hTa
      · exact ⟨⟨a, hDa⟩, ⟨b, hw⟩⟩
      · exact False.elim (hNoEdge (.inr b) (.inl a) hw hOa ((G.adj_inr_inl b a).mpr hadj))
      · exact False.elim (hnT hTa)
  have hDO_both : (∃ a, D_other (.inl a)) ∧ (∃ b, D_other (.inr b)) := by
    rcases hDO_ne with ⟨w, hw⟩
    have hnb_T : cardFin n (fun b => T (.inr b)) ≤ cardV n T := by rw [cardV_eq_add]; omega
    have hna_T : cardFin n (fun a => T (.inl a)) ≤ cardV n T := by rw [cardV_eq_add]; omega
    cases w with
    | inl a =>
      have hdeg : δ ≤ cardFin n (fun b => G.adjAB a b) := by
        simpa [deg_inl, degA] using hmin (.inl a)
      have hb_ex : ∃ b, G.adjAB a b ∧ ¬ T (.inr b) := Classical.byContradiction fun hnone => by
        have hsub : cardFin n (fun b => G.adjAB a b) ≤ cardFin n (fun b => T (.inr b)) :=
          cardFin_mono (fun b hadj => Classical.byContradiction fun hnT => hnone ⟨b, hadj, hnT⟩)
        omega
      rcases hb_ex with ⟨b, hadj, hnT⟩
      rcases hPart (.inr b) with hDb | hOb | hTb
      · exact False.elim (hNoEdge (.inr b) (.inl a) hDb hw ((G.adj_inr_inl b a).mpr hadj))
      · exact ⟨⟨a, hw⟩, ⟨b, hOb⟩⟩
      · exact False.elim (hnT hTb)
    | inr b =>
      have hdeg : δ ≤ cardFin n (fun a => G.adjAB a b) := by
        simpa [deg_inr, degB] using hmin (.inr b)
      have ha_ex : ∃ a, G.adjAB a b ∧ ¬ T (.inl a) := Classical.byContradiction fun hnone => by
        have hsub : cardFin n (fun a => G.adjAB a b) ≤ cardFin n (fun a => T (.inl a)) :=
          cardFin_mono (fun a hadj => Classical.byContradiction fun hnT => hnone ⟨a, hadj, hnT⟩)
        omega
      rcases ha_ex with ⟨a, hadj, hnT⟩
      rcases hPart (.inl a) with hDa | hOa | hTa
      · exact False.elim (hNoEdge (.inl a) (.inr b) hDa hw ((G.adj_inl_inr a b).mpr hadj))
      · exact ⟨⟨a, hOa⟩, ⟨b, hw⟩⟩
      · exact False.elim (hnT hTa)
  rcases hD_both with ⟨⟨aD, haD⟩, ⟨bD, hbD⟩⟩
  rcases hDO_both with ⟨⟨aO, haO⟩, ⟨bO, hbO⟩⟩
  have hn_delta1 : δ + 1 ≤ n := by
    have hnot_adj : ¬ G.adjAB aD bO := fun hadj =>
      hNoEdge (.inl aD) (.inr bO) haD hbO ((G.adj_inl_inr aD bO).mpr hadj)
    have hlt : cardFin n (fun a => G.adjAB a bO) < cardFin n (fun _ : Fin n => True) :=
      cardFin_strict_mono (fun _ _ => trivial) ⟨aD, hnot_adj, trivial⟩
    have hdeg : δ ≤ cardFin n (fun a => G.adjAB a bO) := by
      simpa [deg_inr, degB] using hmin (.inr bO)
    have htrue : cardFin n (fun _ : Fin n => True) = n := cardFin_true n
    omega
  have hpartA : cardFin n (fun a => D (.inl a)) +
      cardFin n (fun a => D_other (.inl a) ∨ T (.inl a)) = n := by
    have hdisj : ∀ a, ¬ (D (.inl a) ∧ (D_other (.inl a) ∨ T (.inl a))) := by
      rintro a ⟨hD, hO | hT⟩
      · exact hDisj_DO (.inl a) ⟨hD, hO⟩
      · exact hDisj_DT (.inl a) ⟨hD, hT⟩
    have hu := cardFin_union_disjoint hdisj
    have hcov : cardFin n (fun a => D (.inl a) ∨ (D_other (.inl a) ∨ T (.inl a))) = n := by
      calc cardFin n (fun a => D (.inl a) ∨ (D_other (.inl a) ∨ T (.inl a)))
        _ = cardFin n (fun _ : Fin n => True) := cardFin_congr (fun a => ⟨fun _ => trivial, fun _ => hPart (.inl a)⟩)
        _ = n := cardFin_true n
    omega
  have hpartB : cardFin n (fun b => D (.inr b)) +
      cardFin n (fun b => D_other (.inr b) ∨ T (.inr b)) = n := by
    have hdisj : ∀ b, ¬ (D (.inr b) ∧ (D_other (.inr b) ∨ T (.inr b))) := by
      rintro b ⟨hD, hO | hT⟩
      · exact hDisj_DO (.inr b) ⟨hD, hO⟩
      · exact hDisj_DT (.inr b) ⟨hD, hT⟩
    have hu := cardFin_union_disjoint hdisj
    have hcov : cardFin n (fun b => D (.inr b) ∨ (D_other (.inr b) ∨ T (.inr b))) = n := by
      calc cardFin n (fun b => D (.inr b) ∨ (D_other (.inr b) ∨ T (.inr b)))
        _ = cardFin n (fun _ : Fin n => True) := cardFin_congr (fun b => ⟨fun _ => trivial, fun _ => hPart (.inr b)⟩)
        _ = n := cardFin_true n
    omega
  have hDA_n : cardFin n (fun a => D (.inl a)) + δ ≤ n := by
    have hdeg : δ ≤ cardFin n (fun a => G.adjAB a bO) := by
      simpa [deg_inr, degB] using hmin (.inr bO)
    have hsub : cardFin n (fun a => G.adjAB a bO) ≤
        cardFin n (fun a => D_other (.inl a) ∨ T (.inl a)) := by
      apply cardFin_mono
      intro a hadj
      rcases hPart (.inl a) with hDa | hOa | hTa
      · exact False.elim (hNoEdge (.inl a) (.inr bO) hDa hbO ((G.adj_inl_inr a bO).mpr hadj))
      · exact Or.inl hOa
      · exact Or.inr hTa
    omega
  have hDB_n : cardFin n (fun b => D (.inr b)) + δ ≤ n := by
    have hdeg : δ ≤ cardFin n (fun b => G.adjAB aO b) := by
      simpa [deg_inl, degA] using hmin (.inl aO)
    have hsub : cardFin n (fun b => G.adjAB aO b) ≤
        cardFin n (fun b => D_other (.inr b) ∨ T (.inr b)) := by
      apply cardFin_mono
      intro b hadj
      rcases hPart (.inr b) with hDb | hOb | hTb
      · exact False.elim (hNoEdge (.inr b) (.inl aO) hDb haO ((G.adj_inr_inl b aO).mpr hadj))
      · exact Or.inl hOb
      · exact Or.inr hTb
    omega
  have hext2 : G.IsMExtendable 2 := G.isBrace_two_extendable_of_n_ge_three hb (by omega)
  have hpl_A : cardFin n (fun a => D (.inl a)) + 2 ≤
      cardFin n (fun b => D (.inr b)) + cardFin n (fun b => T (.inr b)) := by
    have hpos : 1 ≤ cardFin n (fun a => D (.inl a)) := cardFin_pos_iff.mpr ⟨aD, haD⟩
    have hexp := G.lemma_6_0_plummer_expansion (m := 2) (by omega) hb.1 (by omega) (by omega)
      hext2 (fun a => D (.inl a)) hpos (by omega)
    have hsub : cardFin n (fun b => ∃ a, D (.inl a) ∧ G.adjAB a b) ≤
        cardFin n (fun b => D (.inr b) ∨ T (.inr b)) := by
      apply cardFin_mono
      rintro b ⟨a, hDa, hadj⟩
      rcases hPart (.inr b) with hDb | hOb | hTb
      · exact Or.inl hDb
      · exact False.elim (hNoEdge (.inl a) (.inr b) hDa hOb ((G.adj_inl_inr a b).mpr hadj))
      · exact Or.inr hTb
    have hdisj := cardFin_union_disjoint (P := fun b => D (.inr b)) (Q := fun b => T (.inr b))
      (fun b ⟨hD, hT⟩ => hDisj_DT (.inr b) ⟨hD, hT⟩)
    omega
  have hpl_B : cardFin n (fun b => D (.inr b)) + 2 ≤
      cardFin n (fun a => D (.inl a)) + cardFin n (fun a => T (.inl a)) := by
    have hpos : 1 ≤ cardFin n (fun b => D (.inr b)) := cardFin_pos_iff.mpr ⟨bD, hbD⟩
    have hexp := G.lemma_6_0_plummer_expansion_B (m := 2) (by omega) hb.1 (by omega) (by omega)
      hext2 (fun b => D (.inr b)) hpos (by omega)
    have hsub : cardFin n (fun a => ∃ b, D (.inr b) ∧ G.adjAB a b) ≤
        cardFin n (fun a => D (.inl a) ∨ T (.inl a)) := by
      apply cardFin_mono
      rintro a ⟨b, hDb, hadj⟩
      rcases hPart (.inl a) with hDa | hOa | hTa
      · exact Or.inl hDa
      · exact False.elim (hNoEdge (.inr b) (.inl a) hDb hOa ((G.adj_inr_inl b a).mpr hadj))
      · exact Or.inr hTa
    have hdisj := cardFin_union_disjoint (P := fun a => D (.inl a)) (Q := fun a => T (.inl a))
      (fun a ⟨hD, hT⟩ => hDisj_DT (.inl a) ⟨hD, hT⟩)
    omega
  have hdeg_DA : δ ≤ cardFin n (fun b => D (.inr b)) + cardFin n (fun b => T (.inr b)) := by
    have hdeg : δ ≤ cardFin n (fun b => G.adjAB aD b) := by
      simpa [deg_inl, degA] using hmin (.inl aD)
    have hsub : cardFin n (fun b => G.adjAB aD b) ≤
        cardFin n (fun b => D (.inr b) ∨ T (.inr b)) := by
      apply cardFin_mono
      intro b hadj
      rcases hPart (.inr b) with hDb | hOb | hTb
      · exact Or.inl hDb
      · exact False.elim (hNoEdge (.inl aD) (.inr b) haD hOb ((G.adj_inl_inr aD b).mpr hadj))
      · exact Or.inr hTb
    have hdisj := cardFin_union_disjoint (P := fun b => D (.inr b)) (Q := fun b => T (.inr b))
      (fun b ⟨hD, hT⟩ => hDisj_DT (.inr b) ⟨hD, hT⟩)
    omega
  have hdeg_DB : δ ≤ cardFin n (fun a => D (.inl a)) + cardFin n (fun a => T (.inl a)) := by
    have hdeg : δ ≤ cardFin n (fun a => G.adjAB a bD) := by
      simpa [deg_inr, degB] using hmin (.inr bD)
    have hsub : cardFin n (fun a => G.adjAB a bD) ≤
        cardFin n (fun a => D (.inl a) ∨ T (.inl a)) := by
      apply cardFin_mono
      intro a hadj
      rcases hPart (.inl a) with hDa | hOa | hTa
      · exact Or.inl hDa
      · exact False.elim (hNoEdge (.inr bD) (.inl a) hbD hOa ((G.adj_inr_inl bD a).mpr hadj))
      · exact Or.inr hTa
    have hdisj := cardFin_union_disjoint (P := fun a => D (.inl a)) (Q := fun a => T (.inl a))
      (fun a ⟨hD, hT⟩ => hDisj_DT (.inl a) ⟨hD, hT⟩)
    omega
  have hDV := cardV_eq_add D
  have hTV := cardV_eq_add T
  exact ⟨hn_delta1, by omega, by omega, hDA_n, hDB_n, hpl_A, hpl_B, by omega, by omega⟩

end MinDegComponents

section AtomBoundaryExpansion
variable {n : Nat}

/-- **Strong Atom Boundary Expansion**: if `(C1, T)` is an atom of a `k`-connected graph
with `k + 1 ≤ |C1|`, then every nonempty `Y ⊆ T` satisfies `|N_{C1}(Y)| ≥ |Y| + 1`. -/
theorem strong_atom_boundary_expansion (G : BipGraph n) {k : Nat}
    (hκ : G.HasConnectivity k) {C1 T Y : V n → Prop}
    (hatom : G.IsAtom k C1 T) (hkC1 : k + 1 ≤ cardV n C1)
    (hYT : ∀ x, Y x → T x) (hYne : ∃ y, Y y) :
    cardV n Y + 1 ≤ cardV n (fun u => C1 u ∧ ∃ y, Y y ∧ G.adj y u) := by
  rcases hatom with ⟨hTcut, hTcard, ⟨r, cd, i, rfl⟩, hmin_atom⟩
  let C1' := cd.CompPiece i
  change k + 1 ≤ cardV n C1' at hkC1
  let U : V n → Prop := fun u => C1' u ∧ ∃ y, Y y ∧ G.adj y u
  change cardV n Y + 1 ≤ cardV n U
  exact Classical.byContradiction fun hlt => by
    have hle : cardV n U ≤ cardV n Y := by omega
    have hYT_le : cardV n Y ≤ cardV n T := cardV_mono hYT
    have hU_lt : cardV n U < cardV n C1' := by omega
    have hw_ex : ∃ w₀, C1' w₀ ∧ ¬ U w₀ := Classical.byContradiction fun hnone => by
      have hsub : cardV n C1' ≤ cardV n U :=
        cardV_mono (fun u hu => Classical.byContradiction fun hnU => hnone ⟨u, hu, hnU⟩)
      omega
    rcases hw_ex with ⟨w₀, hw₀C, hw₀U⟩
    rcases hYne with ⟨y₀, hy₀Y⟩
    have hy₀T : T y₀ := hYT y₀ hy₀Y
    have hr2 : 2 ≤ r := ComponentDecomp.two_le_of_cut G cd hTcut
    have htouch := G.min_cut_touches_every_component hκ cd hTcard hr2 y₀ hy₀T i
    rcases htouch with ⟨u₀, hu₀C, hadj₀⟩
    have hu₀U : U u₀ := ⟨hu₀C, y₀, hy₀Y, hadj₀⟩
    let X : V n → Prop := fun v => U v ∨ (T v ∧ ¬ Y v)
    have hdisj_UT : ∀ v, ¬ (U v ∧ T v ∧ ¬ Y v) := fun v ⟨hU, hT, _⟩ =>
      (G.compOf_subset hU.1).2 hT
    have hX_sum : cardV n X = cardV n U + cardV n (fun v => T v ∧ ¬ Y v) :=
      cardV_union_disjoint hdisj_UT
    have hTY_sum : cardV n (fun v => T v ∧ Y v) + cardV n (fun v => T v ∧ ¬ Y v) = cardV n T :=
      cardV_add_compl T Y
    have hTY_eq : cardV n (fun v => T v ∧ Y v) = cardV n Y :=
      cardV_congr (fun v => ⟨fun h => h.2, fun h => ⟨hYT v h, h⟩⟩)
    have hX_le : cardV n X ≤ k := by omega
    have hstay : ∀ {a b : V n}, G.ReachIn (fun z => True ∧ ¬ X z) a b →
        (C1' a ∧ ¬ U a) → (C1' b ∧ ¬ U b) := by
      intro a b hr ⟨haC, haU⟩
      induction hr with
      | refl _ => exact ⟨haC, haU⟩
      | step _hab' hz hadj ih =>
        rename_i a' z
        rcases ih with ⟨ha'C, ha'U⟩
        have hnXz : ¬ X z := hz.2
        have hnUz : ¬ U z := fun hUz => hnXz (Or.inl hUz)
        have hC1z : C1' z := by
          by_cases hTz : T z
          · have hYz : Y z := Classical.byContradiction fun hnYz => hnXz (Or.inr ⟨hTz, hnYz⟩)
            exact False.elim (ha'U ⟨ha'C, z, hYz, G.adj_symm hadj⟩)
          · rcases cd.piece_closed i ha'C trivial hadj with hT | hC
            · exact False.elim (hTz hT)
            · exact hC
        exact ⟨hC1z, hnUz⟩
    have hnXw₀ : ¬ X w₀ := by
      rintro (hUw | ⟨hTw, _⟩)
      · exact hw₀U hUw
      · exact (G.compOf_subset hw₀C).2 hTw
    have hnXy₀ : ¬ X y₀ := by
      rintro (hUy | ⟨_, hnYy⟩)
      · exact (G.compOf_subset hUy.1).2 hy₀T
      · exact hnYy hy₀Y
    have hXcut : G.IsVertexCut X := by
      refine ⟨w₀, y₀, trivial, hnXw₀, trivial, hnXy₀, fun hreach => ?_⟩
      have := hstay hreach ⟨hw₀C, hw₀U⟩
      exact (G.compOf_subset this.1).2 hy₀T
    have hkX : k ≤ cardV n X := hκ.1 X hXcut
    have hX_eq : cardV n X = k := by omega
    rcases G.exists_componentDecomp (fun _ => True) X with ⟨r', ⟨cd'⟩⟩
    rcases cd'.cover w₀ ⟨trivial, hnXw₀⟩ with ⟨i', hi'⟩
    have hsub_C : ∀ z, cd'.CompPiece i' z → C1' z := by
      intro z hz
      exact (hstay (G.compOf_trans (G.compOf_symm hi') hz) ⟨hw₀C, hw₀U⟩).1
    have hnu₀ : ¬ cd'.CompPiece i' u₀ := fun hu₀ =>
      (hstay (G.compOf_trans (G.compOf_symm hi') hu₀) ⟨hw₀C, hw₀U⟩).2 hu₀U
    have hlt_atom : cardV n (cd'.CompPiece i') < cardV n C1' :=
      cardV_strict_mono hsub_C ⟨u₀, hnu₀, hu₀C⟩
    have hmin_le := hmin_atom X r' cd' i' hXcut hX_eq
    dsimp only [C1'] at hlt_atom
    omega

/-- Boundary expansion for any closed region `D` separated from nonempty `D_other` by a `k`-cut `T`:
if `k + 1 ≤ |D|` and `G` is `k`-connected, every `Y ⊆ T` has `|N_D(Y)| ≥ |Y|`. -/
theorem boundary_expansion_ge_of_kappa (G : BipGraph n) {k : Nat}
    (hκ : G.HasConnectivity k) {D D_other T Y : V n → Prop}
    (hDisj_DT : ∀ v, ¬ (D v ∧ T v))
    (hNoEdge : ∀ u v, D u → ¬ D v → ¬ T v → ¬ G.adj u v)
    (hTcard : cardV n T = k) (hkD : k + 1 ≤ cardV n D)
    (hYT : ∀ x, Y x → T x) (hDO_ne : ∃ w, D_other w)
    (hDisj_DO : ∀ v, ¬ (D v ∧ D_other v)) (hDisj_OT : ∀ v, ¬ (D_other v ∧ T v)) :
    cardV n Y ≤ cardV n (fun u => D u ∧ ∃ y, Y y ∧ G.adj y u) := by
  let U : V n → Prop := fun u => D u ∧ ∃ y, Y y ∧ G.adj y u
  change cardV n Y ≤ cardV n U
  exact Classical.byContradiction fun hlt => by
    have hlt' : cardV n U < cardV n Y := by omega
    have hY_le : cardV n Y ≤ cardV n T := cardV_mono hYT
    have hU_ltD : cardV n U < cardV n D := by omega
    have hw_ex : ∃ w₀, D w₀ ∧ ¬ U w₀ := Classical.byContradiction fun hnone => by
      have hsub : cardV n D ≤ cardV n U :=
        cardV_mono (fun u hu => Classical.byContradiction fun hnU => hnone ⟨u, hu, hnU⟩)
      omega
    rcases hw_ex with ⟨w₀, hw₀D, hw₀U⟩
    rcases hDO_ne with ⟨w₁, hw₁O⟩
    let X : V n → Prop := fun v => U v ∨ (T v ∧ ¬ Y v)
    have hdisj_UT : ∀ v, ¬ (U v ∧ T v ∧ ¬ Y v) := fun v ⟨hU, hT, _⟩ =>
      hDisj_DT v ⟨hU.1, hT⟩
    have hX_sum : cardV n X = cardV n U + cardV n (fun v => T v ∧ ¬ Y v) :=
      cardV_union_disjoint hdisj_UT
    have hTY_sum : cardV n (fun v => T v ∧ Y v) + cardV n (fun v => T v ∧ ¬ Y v) = cardV n T :=
      cardV_add_compl T Y
    have hTY_eq : cardV n (fun v => T v ∧ Y v) = cardV n Y :=
      cardV_congr (fun v => ⟨fun h => h.2, fun h => ⟨hYT v h, h⟩⟩)
    have hX_lt : cardV n X < k := by omega
    have hstay : ∀ {a b : V n}, G.ReachIn (fun z => True ∧ ¬ X z) a b →
        (D a ∧ ¬ U a) → (D b ∧ ¬ U b) := by
      intro a b hr ⟨haD, haU⟩
      induction hr with
      | refl _ => exact ⟨haD, haU⟩
      | step _hab' hz hadj ih =>
        rename_i a' z
        rcases ih with ⟨ha'D, ha'U⟩
        have hnXz : ¬ X z := hz.2
        have hnUz : ¬ U z := fun hUz => hnXz (Or.inl hUz)
        have hDz : D z := by
          by_cases hTz : T z
          · have hYz : Y z := Classical.byContradiction fun hnYz => hnXz (Or.inr ⟨hTz, hnYz⟩)
            exact False.elim (ha'U ⟨ha'D, z, hYz, G.adj_symm hadj⟩)
          · exact Classical.byContradiction fun hnDz => hNoEdge a' z ha'D hnDz hTz hadj
        exact ⟨hDz, hnUz⟩
    have hnXw₀ : ¬ X w₀ := by
      rintro (hUw | ⟨hTw, _⟩)
      · exact hw₀U hUw
      · exact hDisj_DT w₀ ⟨hw₀D, hTw⟩
    have hnXw₁ : ¬ X w₁ := by
      rintro (hUw | ⟨hTw, _⟩)
      · exact hDisj_DO w₁ ⟨hUw.1, hw₁O⟩
      · exact hDisj_OT w₁ ⟨hw₁O, hTw⟩
    have hXcut : G.IsVertexCut X := by
      refine ⟨w₀, w₁, trivial, hnXw₀, trivial, hnXw₁, fun hreach => ?_⟩
      exact hDisj_DO w₁ ⟨(hstay hreach ⟨hw₀D, hw₀U⟩).1, hw₁O⟩
    have hkX := hκ.1 X hXcut
    omega

end AtomBoundaryExpansion

section ExactPartition
variable {n : Nat}

/-- Finite subset optimization over any list: if `f` respects predicate extensionality,
there exists `M` supported in `l` maximizing `f M`. -/
theorem exists_max_subset (l : List (V n)) (f : (V n → Prop) → Nat)
    (hf_ext : ∀ P Q : V n → Prop, (∀ x, P x ↔ Q x) → f P = f Q) :
    ∃ M : V n → Prop, (∀ x, M x → x ∈ l) ∧ ∀ M' : V n → Prop, (∀ x, M' x → x ∈ l) → f M' ≤ f M := by
  induction l generalizing f with
  | nil =>
    refine ⟨fun _ => False, fun _ h => False.elim h, fun M' hM' => ?_⟩
    exact Nat.le_of_eq (hf_ext M' (fun _ => False) (fun x => ⟨fun hx => False.elim (List.not_mem_nil (hM' x hx)), fun h => False.elim h⟩))
  | cons a as ih =>
    have hf₀ := ih f hf_ext
    let g : (V n → Prop) → Nat := fun S => f (fun x => x = a ∨ S x)
    have hg_ext : ∀ P Q : V n → Prop, (∀ x, P x ↔ Q x) → g P = g Q := by
      intro P Q hPQ
      refine hf_ext _ _ (fun x => ?_)
      constructor
      · rintro (rfl | hx)
        · exact Or.inl rfl
        · exact Or.inr ((hPQ x).mp hx)
      · rintro (rfl | hx)
        · exact Or.inl rfl
        · exact Or.inr ((hPQ x).mpr hx)
    rcases hf₀ with ⟨M₀, hM₀_mem, hM₀_max⟩
    rcases ih g hg_ext with ⟨S₁, hS₁_mem, hS₁_max⟩
    let M₁ : V n → Prop := fun x => x = a ∨ S₁ x
    by_cases hcmp : f M₀ ≤ f M₁
    · refine ⟨M₁, fun x hx => by
          rcases hx with rfl | hx
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem a (hS₁_mem x hx), ?_⟩
      intro M' hM'
      by_cases ha : M' a
      · let S' : V n → Prop := fun x => M' x ∧ x ≠ a
        have hS'_mem : ∀ x, S' x → x ∈ as := fun x ⟨hxM, hxa⟩ => by
          rcases List.mem_cons.mp (hM' x hxM) with rfl | hmem
          · exact False.elim (hxa rfl)
          · exact hmem
        have heq : f M' = g S' := hf_ext M' (fun x => x = a ∨ S' x) fun x => by
          constructor
          · intro hx
            by_cases hxa : x = a
            · exact Or.inl hxa
            · exact Or.inr ⟨hx, hxa⟩
          · rintro (rfl | ⟨hx, _⟩) <;> assumption
        have hle := hS₁_max S' hS'_mem
        change g S' ≤ f M₁ at hle
        rw [← heq] at hle
        exact hle
      · have hM'_mem : ∀ x, M' x → x ∈ as := fun x hxM => by
          rcases List.mem_cons.mp (hM' x hxM) with rfl | hmem
          · exact False.elim (ha hxM)
          · exact hmem
        exact Nat.le_trans (hM₀_max M' hM'_mem) hcmp
    · refine ⟨M₀, fun x hx => List.mem_cons_of_mem a (hM₀_mem x hx), ?_⟩
      intro M' hM'
      by_cases ha : M' a
      · let S' : V n → Prop := fun x => M' x ∧ x ≠ a
        have hS'_mem : ∀ x, S' x → x ∈ as := fun x ⟨hxM, hxa⟩ => by
          rcases List.mem_cons.mp (hM' x hxM) with rfl | hmem
          · exact False.elim (hxa rfl)
          · exact hmem
        have heq : f M' = g S' := hf_ext M' (fun x => x = a ∨ S' x) fun x => by
          constructor
          · intro hx
            by_cases hxa : x = a
            · exact Or.inl hxa
            · exact Or.inr ⟨hx, hxa⟩
          · rintro (rfl | ⟨hx, _⟩) <;> assumption
        have hle := hS₁_max S' hS'_mem
        change g S' ≤ f M₁ at hle
        omega
      · have hM'_mem : ∀ x, M' x → x ∈ as := fun x hxM => by
          rcases List.mem_cons.mp (hM' x hxM) with rfl | hmem
          · exact False.elim (ha hxM)
          · exact hmem
        exact hM₀_max M' hM'_mem

private theorem listSum_ext_V {n : Nat} (f g : V n → Nat) (h : ∀ x, f x = g x) :
    listSum (allV n) f = listSum (allV n) g :=
  listSum_congr (fun x _ => h x)

private theorem listSum_split_pred {α : Type _} (l : List α)
    (P Q R : α → Prop)
    [dP : ∀ x, Decidable (P x)] [dQ : ∀ x, Decidable (Q x)] [dR : ∀ x, Decidable (R x)]
    (h : ∀ x, R x ↔ P x ∨ Q x) (hdisj : ∀ x, ¬ (P x ∧ Q x)) (f : α → Nat) :
    listSum l (fun x => if R x then f x else 0) =
      listSum l (fun x => if P x then f x else 0) +
      listSum l (fun x => if Q x then f x else 0) := by
  have h1 : listSum l (fun x => if R x then f x else 0) =
      listSum l (fun x => (if P x then f x else 0) + (if Q x then f x else 0)) := by
    apply listSum_congr
    intro x _
    cases dP x with
    | isTrue hp =>
      cases dQ x with
      | isTrue hq => exact False.elim (hdisj x ⟨hp, hq⟩)
      | isFalse _ =>
        cases dR x with
        | isTrue _ => exact (Nat.add_zero (f x)).symm
        | isFalse hnr => exact False.elim (hnr ((h x).mpr (Or.inl hp)))
    | isFalse hnp =>
      cases dQ x with
      | isTrue hq =>
        cases dR x with
        | isTrue _ => exact (Nat.zero_add (f x)).symm
        | isFalse hnr => exact False.elim (hnr ((h x).mpr (Or.inr hq)))
      | isFalse hnq =>
        cases dR x with
        | isTrue hr =>
          rcases (h x).mp hr with hp | hq
          · exact False.elim (hnp hp)
          · exact False.elim (hnq hq)
        | isFalse _ => rfl
  rw [h1, listSum_add]

private theorem listSum_ite_one_eq_listCard {α : Type _} (P : α → Prop) [∀ x, Decidable (P x)] :
    ∀ l : List α, listSum l (fun x => if P x then 1 else 0) = listCard l P
  | [] => rfl
  | a :: as => by
    simp only [listSum_cons, listCard_cons]
    have ih := listSum_ite_one_eq_listCard P as
    by_cases ha : P a
    · simp [ha, ih]
    · simp [ha, ih]

private theorem listSum_eq_zero_of_all_zero {α : Type _} (g : α → Nat) :
    ∀ l : List α, (∀ x ∈ l, g x = 0) → listSum l g = 0
  | [], _ => rfl
  | a :: as, hz => by
    rw [listSum_cons, hz a List.mem_cons_self,
      listSum_eq_zero_of_all_zero g as (fun x hx => hz x (List.mem_cons_of_mem a hx))]

private theorem listSum_ite_eq_singleton {α : Type _} (w : α) (f : α → Nat)
    [d : ∀ x, Decidable (x = w)] :
    ∀ l : List α, l.Nodup → w ∈ l → listSum l (fun x => @ite Nat (x = w) (d x) (f x) 0) = f w
  | [], _, hw => False.elim (List.not_mem_nil hw)
  | a :: as, hnd, hw => by
    rw [listSum_cons]
    rcases List.mem_cons.mp hw with hwa | hmem
    · subst hwa
      have hz : listSum as (fun x => @ite Nat (x = w) (d x) (f x) 0) = 0 :=
        listSum_eq_zero_of_all_zero _ as (fun x hxs => by
          have hne : x ≠ w := fun h => (List.nodup_cons.mp hnd).1 (h ▸ hxs)
          cases d x with
          | isTrue heq => exact False.elim (hne heq)
          | isFalse _ => rfl)
      cases d w with
      | isTrue _ => simpa using hz
      | isFalse hne => exact False.elim (hne rfl)
    · have hne : a ≠ w := fun h => (List.nodup_cons.mp hnd).1 (h ▸ hmem)
      have hite : @ite Nat (a = w) (d a) (f a) 0 = 0 := by
        cases d a with
        | isTrue heq => exact False.elim (hne heq)
        | isFalse _ => rfl
      rw [hite, Nat.zero_add]
      exact listSum_ite_eq_singleton w f as (List.nodup_cons.mp hnd).2 hmem

private theorem listSum_ite_card_ext {n : Nat} (G : BipGraph n) (P Q : V n → Prop)
    [dP : ∀ x, Decidable (P x)] [dQ : ∀ x, Decidable (Q x)] (hPQ : ∀ x, P x ↔ Q x) :
    listSum (allV n) (fun x => if P x then cardV n (fun y => P y ∧ G.adj x y) else 0) =
    listSum (allV n) (fun x => if Q x then cardV n (fun y => Q y ∧ G.adj x y) else 0) := by
  apply listSum_congr; intro x _
  have hc : cardV n (fun y => P y ∧ G.adj x y) = cardV n (fun y => Q y ∧ G.adj x y) :=
    cardV_congr (fun y => ⟨fun ⟨hp, ha⟩ => ⟨(hPQ y).mp hp, ha⟩, fun ⟨hq, ha⟩ => ⟨(hPQ y).mpr hq, ha⟩⟩)
  cases dP x with
  | isTrue hp =>
    cases dQ x with
    | isTrue _ => exact hc
    | isFalse hnq => exact False.elim (hnq ((hPQ x).mp hp))
  | isFalse hnp =>
    cases dQ x with
    | isTrue hq => exact False.elim (hnp ((hPQ x).mpr hq))
    | isFalse _ => rfl

private noncomputable def doubleEdges (G : BipGraph n) (S : V n → Prop) : Nat :=
  listSum (allV n) (fun x => if S x then cardV n (fun y => S y ∧ G.adj x y) else 0)

private theorem doubleEdges_congr (G : BipGraph n) {P Q : V n → Prop} (hPQ : ∀ x, P x ↔ Q x) :
    G.doubleEdges P = G.doubleEdges Q :=
  @listSum_ite_card_ext n G P Q (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _) hPQ

private theorem twiceEdges_remove_aux (G : BipGraph n) (M M' : V n → Prop) (w : V n)
    (hw : M w) (hM' : ∀ x, M' x ↔ M x ∧ x ≠ w) :
    G.doubleEdges M' + 2 * cardV n (fun y => M y ∧ G.adj w y) = G.doubleEdges M := by
  dsimp only [doubleEdges]
  have hdisj_self : ∀ x, cardV n (fun y => M y ∧ G.adj x y) =
      cardV n (fun y => M' y ∧ G.adj x y) + (if M w ∧ G.adj x w then 1 else 0) := by
    intro x
    have hc := cardV_add_compl (fun y => M y ∧ G.adj x y) (fun y => y = w)
    have h1 : cardV n (fun y => (M y ∧ G.adj x y) ∧ ¬ (y = w)) =
        cardV n (fun y => M' y ∧ G.adj x y) :=
      cardV_congr (fun y => by
        have hy := hM' y
        constructor
        · rintro ⟨⟨hm, ha⟩, hne⟩; exact ⟨hy.mpr ⟨hm, hne⟩, ha⟩
        · rintro ⟨hm', ha⟩; exact ⟨⟨(hy.mp hm').1, ha⟩, (hy.mp hm').2⟩)
    have h2 : cardV n (fun y => (M y ∧ G.adj x y) ∧ y = w) =
        if M w ∧ G.adj x w then 1 else 0 := by
      by_cases h : M w ∧ G.adj x w
      · simp only [h]
        rw [← cardV_singleton w]
        apply cardV_congr; intro y; constructor
        · rintro ⟨_, hy⟩; exact hy
        · rintro rfl; exact ⟨h, rfl⟩
      · simp only [h, ite_false]
        rw [← cardV_false n]
        apply cardV_congr; intro y; constructor
        · rintro ⟨hxy, rfl⟩; exact h hxy
        · intro hf; exact False.elim hf
    omega
  have hsum_step : listSum (allV n) (fun x => if M' x then cardV n (fun y => M y ∧ G.adj x y) else 0) =
      listSum (allV n) (fun x => if M' x then cardV n (fun y => M' y ∧ G.adj x y) else 0) +
      listSum (allV n) (fun x => if M' x ∧ G.adj x w then 1 else 0) := by
    have hs := listSum_congr (l := allV n) (f := fun x => if M' x then cardV n (fun y => M y ∧ G.adj x y) else 0)
      (g := fun x => (if M' x then cardV n (fun y => M' y ∧ G.adj x y) else 0) + (if M' x ∧ G.adj x w then 1 else 0))
      (fun x _ => by
        by_cases hx : M' x
        · have hx1 := hdisj_self x
          by_cases hxw : G.adj x w
          · simp [hx, hw, hxw, hx1]
          · simp [hx, hxw, hx1]
        · simp [hx])
    rw [hs, listSum_add]
  have hsum_w : listSum (allV n) (fun x => if M' x ∧ G.adj x w then 1 else 0) =
      cardV n (fun y => M y ∧ G.adj w y) := by
    have h1 := listSum_ite_one_eq_listCard (fun x => M' x ∧ G.adj x w) (allV n)
    change listSum (allV n) (fun x => if M' x ∧ G.adj x w then 1 else 0) = cardV n (fun x => M' x ∧ G.adj x w) at h1
    rw [h1]
    apply cardV_congr
    intro y
    constructor
    · rintro ⟨hyM', hyw⟩; exact ⟨((hM' y).mp hyM').1, G.adj_symm hyw⟩
    · rintro ⟨hyM, hwy⟩
      have hne : y ≠ w := fun heq => G.adj_irrefl w (heq ▸ hwy)
      exact ⟨(hM' y).mpr ⟨hyM, hne⟩, G.adj_symm hwy⟩
  have hsum_M : listSum (allV n) (fun x => if M x then cardV n (fun y => M y ∧ G.adj x y) else 0) =
      listSum (allV n) (fun x => if M' x then cardV n (fun y => M y ∧ G.adj x y) else 0) +
      cardV n (fun y => M y ∧ G.adj w y) := by
    have hSplit := listSum_split_pred (allV n) M' (fun x => x = w) M
      (fun x => ⟨fun hx => if h : x = w then Or.inr h else Or.inl ((hM' x).mpr ⟨hx, h⟩),
        fun h => h.elim (fun h' => ((hM' x).mp h').1) (fun hx => hx ▸ hw)⟩)
      (fun x ⟨hxM', hxw⟩ => ((hM' x).mp hxM').2 hxw)
      (fun x => cardV n (fun y => M y ∧ G.adj x y))
    have hsing := listSum_ite_eq_singleton w (fun x => cardV n (fun y => M y ∧ G.adj x y))
      (allV n) (nodup_allV n) (mem_allV w)
    rw [hSplit, hsing]
  omega

/-- Helper: removing `w` from `M` subtracts `2 * d_M(w)` from `∑_{x ∈ M} d_M(x)`. -/
private theorem twiceEdges_remove (G : BipGraph n) (M : V n → Prop) (w : V n) (hw : M w) :
    G.doubleEdges (fun x => M x ∧ x ≠ w) + 2 * cardV n (fun y => M y ∧ G.adj w y) =
    G.doubleEdges M :=
  G.twiceEdges_remove_aux M (fun x => M x ∧ x ≠ w) w hw (fun _ => Iff.rfl)

/-- **Exact Partition Lemma** (unified for `k + 1 + bonus ≤ δ`, `bonus ∈ {0, 1}`):
Given a partition `C1 ⊔ C2 ⊔ T = V n` with no edges between `C1` and `C2`, `|T| = k`, and
`δ(G) ≥ δ ≥ k + 1 + bonus`, there exists a partition `T = M1 ⊔ M2` such that:
- every `w ∈ M1` satisfies `|M1| + bonus ≤ d_{C1}(w) + d_{M1}(w)`, and
- every `w ∈ M2` satisfies `|M2| + bonus ≤ d_{C2}(w) + d_{M2}(w)`. -/
theorem exact_partition_lemma_gen (G : BipGraph n) {δ k bonus : Nat}
    (hmin : G.MinDegAtLeast δ) (hbonus : bonus ≤ 1) (hkδ : k + 1 + bonus ≤ δ)
    {C1 C2 T : V n → Prop}
    (hPart : ∀ v, C1 v ∨ C2 v ∨ T v)
    (hDisj12 : ∀ v, ¬ (C1 v ∧ C2 v))
    (hDisj1T : ∀ v, ¬ (C1 v ∧ T v))
    (hDisj2T : ∀ v, ¬ (C2 v ∧ T v))
    (_hNoEdge : ∀ u v, C1 u → C2 v → ¬ G.adj u v)
    (hTcard : cardV n T = k) :
    ∃ M1 M2 : V n → Prop,
      (∀ v, M1 v → T v) ∧
      (∀ v, M2 v → T v) ∧
      (∀ v, T v ↔ M1 v ∨ M2 v) ∧
      (∀ v, ¬ (M1 v ∧ M2 v)) ∧
      (∀ w, M1 w → cardV n M1 + bonus ≤
        cardV n (fun u => C1 u ∧ G.adj w u) + cardV n (fun u => M1 u ∧ G.adj w u)) ∧
      (∀ w, M2 w → cardV n M2 + bonus ≤
        cardV n (fun u => C2 u ∧ G.adj w u) + cardV n (fun u => M2 u ∧ G.adj w u)) := by
  let dC1 : V n → Nat := fun w => cardV n (fun u => C1 u ∧ G.adj w u)
  let dC2 : V n → Nat := fun w => cardV n (fun u => C2 u ∧ G.adj w u)
  let sumD : (V n → Prop) → (V n → Nat) → Nat := fun S f =>
    listSum (allV n) (fun x => if S x then f x else 0)
  let psi : (V n → Prop) → Nat := fun M1 =>
    let M1T : V n → Prop := fun x => T x ∧ M1 x
    let M2T : V n → Prop := fun x => T x ∧ ¬ M1 x
    let m1 := cardV n M1T
    let m2 := cardV n M2T
    2 * sumD M1T dC1 + G.doubleEdges M1T +
    2 * sumD M2T dC2 + G.doubleEdges M2T +
    (k * k - (m1 * (m1 - 1) + m2 * (m2 - 1)))
  have hpsi_ext : ∀ P Q : V n → Prop, (∀ x, P x ↔ Q x) → psi P = psi Q := by
    intro P Q hPQ
    have hPT_ext : ∀ x, (T x ∧ P x) ↔ (T x ∧ Q x) := fun x =>
      ⟨fun ⟨ht, hp⟩ => ⟨ht, (hPQ x).mp hp⟩, fun ⟨ht, hq⟩ => ⟨ht, (hPQ x).mpr hq⟩⟩
    have hQT_ext : ∀ x, (T x ∧ ¬ P x) ↔ (T x ∧ ¬ Q x) := fun x =>
      ⟨fun ⟨ht, hp⟩ => ⟨ht, fun hq => hp ((hPQ x).mpr hq)⟩,
       fun ⟨ht, hq⟩ => ⟨ht, fun hp => hq ((hPQ x).mp hp)⟩⟩
    have hm1 : cardV n (fun x => T x ∧ P x) = cardV n (fun x => T x ∧ Q x) := cardV_congr hPT_ext
    have hm2 : cardV n (fun x => T x ∧ ¬ P x) = cardV n (fun x => T x ∧ ¬ Q x) := cardV_congr hQT_ext
    have hs1 : sumD (fun x => T x ∧ P x) dC1 = sumD (fun x => T x ∧ Q x) dC1 :=
      listSum_congr (fun x _ => by
        by_cases h : T x ∧ P x
        · have h' := (hPT_ext x).mp h; simp [h, h']
        · have h' : ¬ (T x ∧ Q x) := fun hq => h ((hPT_ext x).mpr hq); simp [h, h'])
    have hs2 : sumD (fun x => T x ∧ ¬ P x) dC2 = sumD (fun x => T x ∧ ¬ Q x) dC2 :=
      listSum_congr (fun x _ => by
        by_cases h : T x ∧ ¬ P x
        · have h' := (hQT_ext x).mp h; simp [h, h']
        · have h' : ¬ (T x ∧ ¬ Q x) := fun hq => h ((hQT_ext x).mpr hq); simp [h, h'])
    have he1 : G.doubleEdges (fun x => T x ∧ P x) = G.doubleEdges (fun x => T x ∧ Q x) :=
      G.doubleEdges_congr hPT_ext
    have he2 : G.doubleEdges (fun x => T x ∧ ¬ P x) = G.doubleEdges (fun x => T x ∧ ¬ Q x) :=
      G.doubleEdges_congr hQT_ext
    dsimp only [psi]
    rw [hm1, hm2, hs1, hs2, he1, he2]
  rcases exists_max_subset (allV n) psi hpsi_ext with ⟨M0, _, hM0_max⟩
  let M1 : V n → Prop := fun x => T x ∧ M0 x
  let M2 : V n → Prop := fun x => T x ∧ ¬ M0 x
  have hM1_sub : ∀ v, M1 v → T v := fun _ h => h.1
  have hM2_sub : ∀ v, M2 v → T v := fun _ h => h.1
  have hM_part : ∀ v, T v ↔ M1 v ∨ M2 v := fun v => by
    constructor
    · intro hv
      by_cases h : M0 v
      · exact Or.inl ⟨hv, h⟩
      · exact Or.inr ⟨hv, h⟩
    · rintro (h | h) <;> exact h.1
  have hM_disj : ∀ v, ¬ (M1 v ∧ M2 v) := fun _ ⟨⟨_, hm⟩, ⟨_, hnm⟩⟩ => hnm hm
  have hm_sum : cardV n M1 + cardV n M2 = k := by
    have hc := cardV_add_compl T M0
    change cardV n M1 + cardV n M2 = cardV n T at hc
    omega
  have hdeg_split : ∀ w, T w →
      dC1 w + cardV n (fun u => M1 u ∧ G.adj w u) +
      (dC2 w + cardV n (fun u => M2 u ∧ G.adj w u)) = G.deg w := by
    intro w _
    have hc1 : cardV n (fun u => M1 u ∧ G.adj w u) + cardV n (fun u => M2 u ∧ G.adj w u) =
        cardV n (fun u => T u ∧ G.adj w u) := by
      have hu := cardV_union_disjoint (P := fun u => M1 u ∧ G.adj w u)
        (Q := fun u => M2 u ∧ G.adj w u) (fun u ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ => hM_disj u ⟨h1, h2⟩)
      have hc : cardV n (fun u => (M1 u ∧ G.adj w u) ∨ (M2 u ∧ G.adj w u)) =
          cardV n (fun u => T u ∧ G.adj w u) := by
        apply cardV_congr; intro u; constructor
        · rintro (⟨h1, ha⟩ | ⟨h2, ha⟩)
          · exact ⟨(hM_part u).mpr (Or.inl h1), ha⟩
          · exact ⟨(hM_part u).mpr (Or.inr h2), ha⟩
        · rintro ⟨hT, ha⟩
          rcases (hM_part u).mp hT with h1 | h2
          · exact Or.inl ⟨h1, ha⟩
          · exact Or.inr ⟨h2, ha⟩
      omega
    have hdisj12 : ∀ u, ¬ ((C1 u ∧ G.adj w u) ∧ (C2 u ∧ G.adj w u)) :=
      fun u ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ => hDisj12 u ⟨h1, h2⟩
    have hdisj12T : ∀ u, ¬ (((C1 u ∧ G.adj w u) ∨ (C2 u ∧ G.adj w u)) ∧ (T u ∧ G.adj w u)) := by
      rintro u ⟨⟨h1, _⟩ | ⟨h2, _⟩, ⟨ht, _⟩⟩
      · exact hDisj1T u ⟨h1, ht⟩
      · exact hDisj2T u ⟨h2, ht⟩
    have hu1 := cardV_union_disjoint hdisj12
    have hu2 := cardV_union_disjoint hdisj12T
    have hGdeg : cardV n (fun u => ((C1 u ∧ G.adj w u) ∨ (C2 u ∧ G.adj w u)) ∨ (T u ∧ G.adj w u)) =
        G.deg w := by
      dsimp only [deg]
      apply cardV_congr; intro u
      constructor
      · rintro ((⟨_, ha⟩ | ⟨_, ha⟩) | ⟨_, ha⟩) <;> exact ha
      · intro ha
        rcases hPart u with h1 | h2 | h3
        · exact Or.inl (Or.inl ⟨h1, ha⟩)
        · exact Or.inl (Or.inr ⟨h2, ha⟩)
        · exact Or.inr ⟨h3, ha⟩
    dsimp only [dC1, dC2]
    omega
  -- Helper proving `m1 + bonus ≤ dC1 w + d_{M1}(w)` for any `w ∈ M1` under symmetric hypothesis
  -- We prove the inequality directly by shifting `w` out of `M1` into `M2`!
  have hm_sq_bound : ∀ a b : Nat, a + b = k → a * (a - 1) + b * (b - 1) ≤ k * k := by
    intro a b hab
    have h1 : a * (a - 1) ≤ a * a := Nat.mul_le_mul_left a (Nat.sub_le a 1)
    have h2 : b * (b - 1) ≤ b * b := Nat.mul_le_mul_left b (Nat.sub_le b 1)
    have h3 : a * a + b * b ≤ (a + b) * (a + b) := by
      rw [Nat.left_distrib, Nat.right_distrib, Nat.right_distrib]
      omega
    rw [hab] at h3
    omega
  have hmove_step : ∀ {P1 P2 : V n → Prop} {DC1 DC2 : V n → Nat}
      (hP1T : ∀ v, P1 v → T v) (_hP2T : ∀ v, P2 v → T v)
      (hP_disj : ∀ v, ¬ (P1 v ∧ P2 v))
      (hmax : ∀ w, P1 w →
        2 * sumD (fun x => P1 x ∧ x ≠ w) DC1 + G.doubleEdges (fun x => P1 x ∧ x ≠ w) +
        2 * sumD (fun x => P2 x ∨ x = w) DC2 + G.doubleEdges (fun x => P2 x ∨ x = w) +
        (k * k - ((cardV n P1 - 1) * (cardV n P1 - 2) + (cardV n P2 + 1) * cardV n P2)) ≤
        2 * sumD P1 DC1 + G.doubleEdges P1 +
        2 * sumD P2 DC2 + G.doubleEdges P2 +
        (k * k - (cardV n P1 * (cardV n P1 - 1) + cardV n P2 * (cardV n P2 - 1))))
      (hdeg_sum : ∀ w, T w → δ ≤ DC1 w + cardV n (fun u => P1 u ∧ G.adj w u) +
        (DC2 w + cardV n (fun u => P2 u ∧ G.adj w u))),
      (hcard_sum : cardV n P1 + cardV n P2 = k) →
      ∀ w, P1 w → cardV n P1 + bonus ≤ DC1 w + cardV n (fun u => P1 u ∧ G.adj w u) := by
    intro P1 P2 DC1 DC2 hP1T _hP2T hP_disj hmax hdeg_sum hcard_sum w hw
    exact Classical.byContradiction fun hlt => by
      have hm1_pos : 1 ≤ cardV n P1 := cardV_pos_iff.mpr ⟨w, hw⟩
      have hsumD_del : sumD (fun x => P1 x ∧ x ≠ w) DC1 + DC1 w = sumD P1 DC1 := by
        have hSplit := @listSum_split_pred (V n) (allV n)
          (fun x => P1 x ∧ x ≠ w) (fun x => x = w) P1
          (fun x => Classical.propDecidable _) (fun x => Classical.propDecidable _) (fun x => Classical.propDecidable _)
          (fun x => ⟨fun hx => if h : x = w then Or.inr h else Or.inl ⟨hx, h⟩,
            fun h => h.elim (fun h' => h'.1) (fun hx => hx ▸ hw)⟩)
          (fun x ⟨h1, h2⟩ => h1.2 h2) DC1
        have hsing := @listSum_ite_eq_singleton (V n) w DC1 (fun x => Classical.propDecidable _) (allV n) (nodup_allV n) (mem_allV w)
        dsimp only [sumD]
        rw [hSplit, hsing]
      have hsumD_add : sumD (fun x => P2 x ∨ x = w) DC2 = sumD P2 DC2 + DC2 w := by
        have hnP2 : ¬ P2 w := fun hp2 => hP_disj w ⟨hw, hp2⟩
        have hSplit := @listSum_split_pred (V n) (allV n)
          P2 (fun x => x = w) (fun x => P2 x ∨ x = w)
          (fun x => Classical.propDecidable _) (fun x => Classical.propDecidable _) (fun x => Classical.propDecidable _)
          (fun _ => Iff.rfl) (fun x ⟨h2, hx⟩ => hnP2 (hx ▸ h2)) DC2
        have hsing := @listSum_ite_eq_singleton (V n) w DC2 (fun x => Classical.propDecidable _) (allV n) (nodup_allV n) (mem_allV w)
        dsimp only [sumD]
        rw [hSplit, hsing]
      have htwice1 := G.twiceEdges_remove P1 w hw
      have htwice2 : G.doubleEdges (fun x => P2 x ∨ x = w) =
          G.doubleEdges P2 + 2 * cardV n (fun u => P2 u ∧ G.adj w u) := by
        let P2' : V n → Prop := fun x => P2 x ∨ x = w
        have hP2w : P2' w := Or.inr rfl
        have hrem := G.twiceEdges_remove P2' w hP2w
        have hce : G.doubleEdges P2 = G.doubleEdges (fun x => P2' x ∧ x ≠ w) :=
          G.doubleEdges_congr fun x => by
            constructor
            · intro hx; exact ⟨Or.inl hx, fun heq => hP_disj w ⟨hw, heq ▸ hx⟩⟩
            · rintro ⟨hx | heq, hne⟩
              · exact hx
              · exact False.elim (hne heq)
        have hcw : cardV n (fun y => P2' y ∧ G.adj w y) = cardV n (fun y => P2 y ∧ G.adj w y) := by
          apply cardV_congr; intro y; constructor
          · rintro ⟨hy | hy, ha⟩
            · exact ⟨hy, ha⟩
            · exact False.elim (G.adj_irrefl _ (hy ▸ ha))
          · rintro ⟨hy, ha⟩; exact ⟨Or.inl hy, ha⟩
        change G.doubleEdges P2' = G.doubleEdges P2 + 2 * cardV n (fun u => P2 u ∧ G.adj w u)
        rw [← hrem, hce, hcw]
      have hpen1 : (cardV n P1 - 1) * (cardV n P1 - 2) + 2 * (cardV n P1 - 1) =
          cardV n P1 * (cardV n P1 - 1) := by
        cases h : cardV n P1 with
        | zero => omega
        | succ a =>
          cases a with
          | zero => simp
          | succ b =>
            have h1 : b + 1 + 1 - 1 = b + 1 := by omega
            have h2 : b + 1 + 1 - 2 = b := by omega
            rw [h1, h2]
            simp only [Nat.add_mul, Nat.mul_add]
            omega
      have hpen2 : (cardV n P2 + 1) * cardV n P2 =
          cardV n P2 * (cardV n P2 - 1) + 2 * cardV n P2 := by
        cases h : cardV n P2 with
        | zero => simp
        | succ b =>
          have h1 : b + 1 - 1 = b := by omega
          rw [h1]
          simp only [Nat.add_mul, Nat.mul_add]
          omega
      have hP1'_eq : cardV n (fun x => P1 x ∧ x ≠ w) = cardV n P1 - 1 := by
        have hc := cardV_sdiff_add (P := P1) (Q := fun x => x = w) (fun _ hx => hx ▸ hw)
        rw [cardV_singleton] at hc
        change cardV n (fun x => P1 x ∧ x ≠ w) + 1 = cardV n P1 at hc
        omega
      have hP2'_eq : cardV n (fun x => P2 x ∨ x = w) = cardV n P2 + 1 := by
        have hu := cardV_union_disjoint (P := P2) (Q := fun x => x = w)
          (fun x ⟨h2, hx⟩ => hP_disj w ⟨hw, hx ▸ h2⟩)
        rw [cardV_singleton] at hu
        exact hu
      have hb1 := hm_sq_bound (cardV n P1) (cardV n P2) hcard_sum
      have hb2 : (cardV n P1 - 1) * (cardV n P1 - 2) + (cardV n P2 + 1) * cardV n P2 ≤ k * k := by
        have hb2_raw := hm_sq_bound (cardV n P1 - 1) (cardV n P2 + 1) (by omega)
        simpa [show cardV n P1 - 1 - 1 = cardV n P1 - 2 by omega,
               show cardV n P2 + 1 - 1 = cardV n P2 by omega] using hb2_raw
      have hmx := hmax w hw
      have hdeg := hdeg_sum w (hP1T w hw)
      omega
  have h1 : ∀ w, M1 w → cardV n M1 + bonus ≤ dC1 w + cardV n (fun u => M1 u ∧ G.adj w u) := by
    apply @hmove_step M1 M2 dC1 dC2 hM1_sub hM2_sub hM_disj
    · intro w hw
      let M0' : V n → Prop := fun x => M0 x ∧ x ≠ w
      have hm_le := hM0_max M0' (fun _ _ => mem_allV _)
      have heq1 : ∀ x, (T x ∧ M0' x) ↔ (M1 x ∧ x ≠ w) := fun x => by
        simp [M1, M0', and_assoc]
      have heq2 : ∀ x, (T x ∧ ¬ M0' x) ↔ (M2 x ∨ x = w) := fun x => by
        constructor
        · rintro ⟨ht, hn⟩
          by_cases hx : x = w
          · exact Or.inr hx
          · exact Or.inl ⟨ht, fun hm => hn ⟨hm, hx⟩⟩
        · rintro (⟨ht, hnm⟩ | rfl)
          · exact ⟨ht, fun ⟨hm, _⟩ => hnm hm⟩
          · exact ⟨hw.1, fun ⟨_, hne⟩ => hne rfl⟩
      have hps : psi M0' =
          2 * sumD (fun x => M1 x ∧ x ≠ w) dC1 + G.doubleEdges (fun x => M1 x ∧ x ≠ w) +
          2 * sumD (fun x => M2 x ∨ x = w) dC2 + G.doubleEdges (fun x => M2 x ∨ x = w) +
          (k * k - ((cardV n M1 - 1) * (cardV n M1 - 2) + (cardV n M2 + 1) * cardV n M2)) := by
        have hM1'_card : cardV n (fun x => T x ∧ M0' x) = cardV n M1 - 1 := by
          have hc1 : cardV n (fun x => T x ∧ M0' x) = cardV n (fun x => M1 x ∧ x ≠ w) := cardV_congr heq1
          have hc2 := cardV_sdiff_add (P := M1) (Q := fun x => x = w) (fun _ hx => hx ▸ hw)
          rw [cardV_singleton] at hc2
          change cardV n (fun x => M1 x ∧ x ≠ w) + 1 = cardV n M1 at hc2
          omega
        have hM2'_card : cardV n (fun x => T x ∧ ¬ M0' x) = cardV n M2 + 1 := by
          have hc1 : cardV n (fun x => T x ∧ ¬ M0' x) = cardV n (fun x => M2 x ∨ x = w) := cardV_congr heq2
          have hu := cardV_union_disjoint (P := M2) (Q := fun x => x = w)
            (fun x ⟨h2, hx⟩ => hM_disj w ⟨hw, hx ▸ h2⟩)
          rw [cardV_singleton] at hu
          omega
        have hs1 : sumD (fun x => T x ∧ M0' x) dC1 = sumD (fun x => M1 x ∧ x ≠ w) dC1 :=
          listSum_congr (fun x _ => by
            by_cases h : T x ∧ M0' x
            · have h' := (heq1 x).mp h; simp [h, h']
            · have h' : ¬ (M1 x ∧ x ≠ w) := fun hq => h ((heq1 x).mpr hq); simp [h, h'])
        have hs2 : sumD (fun x => T x ∧ ¬ M0' x) dC2 = sumD (fun x => M2 x ∨ x = w) dC2 :=
          listSum_congr (fun x _ => by
            by_cases h : T x ∧ ¬ M0' x
            · have h' := (heq2 x).mp h; simp [h, h']
            · have h' : ¬ (M2 x ∨ x = w) := fun hq => h ((heq2 x).mpr hq); simp [h, h'])
        have he1 : G.doubleEdges (fun x => T x ∧ M0' x) = G.doubleEdges (fun x => M1 x ∧ x ≠ w) :=
          G.doubleEdges_congr heq1
        have he2 : G.doubleEdges (fun x => T x ∧ ¬ M0' x) = G.doubleEdges (fun x => M2 x ∨ x = w) :=
          G.doubleEdges_congr heq2
        dsimp only [psi]
        rw [hM1'_card, hM2'_card, hs1, hs2, he1, he2]
        have hminus : cardV n M1 - 1 - 1 = cardV n M1 - 2 := by omega
        have hplus : cardV n M2 + 1 - 1 = cardV n M2 := by omega
        rw [hminus, hplus]
      rw [← hps]
      exact hm_le
    · intro w hwT
      have hds := hdeg_split w hwT
      have hmw := hmin w
      omega
    · exact hm_sum
  have h2 : ∀ w, M2 w → cardV n M2 + bonus ≤ dC2 w + cardV n (fun u => M2 u ∧ G.adj w u) := by
    apply @hmove_step M2 M1 dC2 dC1 hM2_sub hM1_sub (fun v ⟨h2, h1⟩ => hM_disj v ⟨h1, h2⟩)
    · intro w hw
      let M0' : V n → Prop := fun x => M0 x ∨ x = w
      have hm_le := hM0_max M0' (fun _ _ => mem_allV _)
      have heq1 : ∀ x, (T x ∧ ¬ M0' x) ↔ (M2 x ∧ x ≠ w) := fun x => by
        constructor
        · rintro ⟨ht, hn⟩; exact ⟨⟨ht, fun hm => hn (Or.inl hm)⟩, fun rfl => hn (Or.inr rfl)⟩
        · rintro ⟨⟨ht, hnm⟩, hne⟩; exact ⟨ht, fun h => h.elim hnm hne⟩
      have heq2 : ∀ x, (T x ∧ M0' x) ↔ (M1 x ∨ x = w) := fun x => by
        constructor
        · rintro ⟨ht, hm | rfl⟩
          · exact Or.inl ⟨ht, hm⟩
          · exact Or.inr rfl
        · rintro (⟨ht, hm⟩ | rfl)
          · exact ⟨ht, Or.inl hm⟩
          · exact ⟨hw.1, Or.inr rfl⟩
      have hps : psi M0' =
          2 * sumD (fun x => M2 x ∧ x ≠ w) dC2 + G.doubleEdges (fun x => M2 x ∧ x ≠ w) +
          2 * sumD (fun x => M1 x ∨ x = w) dC1 + G.doubleEdges (fun x => M1 x ∨ x = w) +
          (k * k - ((cardV n M2 - 1) * (cardV n M2 - 2) + (cardV n M1 + 1) * cardV n M1)) := by
        have hM2'_card : cardV n (fun x => T x ∧ ¬ M0' x) = cardV n M2 - 1 := by
          have hc1 : cardV n (fun x => T x ∧ ¬ M0' x) = cardV n (fun x => M2 x ∧ x ≠ w) := cardV_congr heq1
          have hc2 := cardV_sdiff_add (P := M2) (Q := fun x => x = w) (fun _ hx => hx ▸ hw)
          rw [cardV_singleton] at hc2
          change cardV n (fun x => M2 x ∧ x ≠ w) + 1 = cardV n M2 at hc2
          omega
        have hM1'_card : cardV n (fun x => T x ∧ M0' x) = cardV n M1 + 1 := by
          have hc1 : cardV n (fun x => T x ∧ M0' x) = cardV n (fun x => M1 x ∨ x = w) := cardV_congr heq2
          have hu := cardV_union_disjoint (P := M1) (Q := fun x => x = w)
            (fun x ⟨h1, hx⟩ => hM_disj w ⟨hx ▸ h1, hw⟩)
          rw [cardV_singleton] at hu
          omega
        have hs1 : sumD (fun x => T x ∧ M0' x) dC1 = sumD (fun x => M1 x ∨ x = w) dC1 :=
          listSum_congr (fun x _ => by
            by_cases h : T x ∧ M0' x
            · have h' := (heq2 x).mp h; simp [h, h']
            · have h' : ¬ (M1 x ∨ x = w) := fun hq => h ((heq2 x).mpr hq); simp [h, h'])
        have hs2 : sumD (fun x => T x ∧ ¬ M0' x) dC2 = sumD (fun x => M2 x ∧ x ≠ w) dC2 :=
          listSum_congr (fun x _ => by
            by_cases h : T x ∧ ¬ M0' x
            · have h' := (heq1 x).mp h; simp [h, h']
            · have h' : ¬ (M2 x ∧ x ≠ w) := fun hq => h ((heq1 x).mpr hq); simp [h, h'])
        have he1 : G.doubleEdges (fun x => T x ∧ M0' x) = G.doubleEdges (fun x => M1 x ∨ x = w) :=
          G.doubleEdges_congr heq2
        have he2 : G.doubleEdges (fun x => T x ∧ ¬ M0' x) = G.doubleEdges (fun x => M2 x ∧ x ≠ w) :=
          G.doubleEdges_congr heq1
        dsimp only [psi]
        rw [hM1'_card, hM2'_card, hs1, hs2, he1, he2]
        have hminus : cardV n M2 - 1 - 1 = cardV n M2 - 2 := by omega
        have hplus : cardV n M1 + 1 - 1 = cardV n M1 := by omega
        rw [hminus, hplus]
        omega
      change psi M0' ≤
          2 * sumD M1 dC1 + G.doubleEdges M1 +
          2 * sumD M2 dC2 + G.doubleEdges M2 +
          (k * k - (cardV n M1 * (cardV n M1 - 1) + cardV n M2 * (cardV n M2 - 1))) at hm_le
      rw [hps, Nat.add_comm (cardV n M1 * (cardV n M1 - 1))] at hm_le
      omega
    · intro w hwT
      have hds := hdeg_split w hwT
      have hmw := hmin w
      omega
    · omega
  exact ⟨M1, M2, hM1_sub, hM2_sub, hM_part, hM_disj, h1, h2⟩

end ExactPartition

end BipGraph
end GorskyKuske
