/-
Copyright (c) 2026 Open Math Problems Contributors.
Complete Resolution of the Strong Gorsky–Kuske Conjecture (`Conjecture 1.5`, arXiv:2602.07331):
Every cycle-conformal brace `G = (A, B)` (`2n ≥ 4` vertices) is complete bipartite `K_{n,n}`.

Axiom Stratification (all checked in `Audit.lean`):
- **Without external graph-theoretic axioms** (`[propext, Classical.choice, Quot.sound]` only):
  - `brace_minDeg_ge_three`, `brace_three_connected`
  - `theorem_nonregular_kappa_ge_minDeg`: every cycle-conformal brace with `δ(G) ≥ 4` has no
    vertex cut of size `< δ(G)` (so `κ(G) = δ(G)` when `G ≠ K_{n,n}`).
  - `dirac_independent_set_B_cycle`: constructive Dirac cyclability for independent sets in `B`.
  - `theorem_brace_three_cut_trivial_A` & `theorem_brace_three_cut_no_two_nonsingleton`:
    internal 4-connectivity / 3-cut triviality of braces with `n ≥ 4`.
  - `theorem_deg3_implies_cubic`: every cycle-conformal brace with `n ≥ 3` and a degree-3
    vertex is 3-regular (cubic).
- **Relative to `watkins_mesner_theorem_1` only** (1967 Theorem 1 for `λ ≥ 3`):
  - `theorem_strong_gorsky_kuske_minDeg_ge_four`: every cycle-conformal brace with `δ(G) ≥ 4`
    is `K_{n,n}`.
  - `theorem_strong_gorsky_kuske_dichotomy`: every cycle-conformal brace is either `K_{n,n}`
    or 3-regular (which resolves Strong Conjecture 1.5 when combined with Gorsky–Kuske
    2026 Theorem 1.3).
- **Relative to `watkins_mesner_theorem_2` only** (1967 Theorem 2 for `λ = 2`):
  - `theorem_cubic_brace_zeta_ge_three`: `ζ(G - v) ≥ 3` for every cubic brace on `2n ≥ 8` vertices.
  - `theorem_cubic_cycle_conformal_brace_eq_K33`: `K_{3,3}` is the unique cubic cycle-conformal brace.
- **Relative to both `watkins_mesner_theorem_1` and `watkins_mesner_theorem_2`**:
  - `theorem_strong_gorsky_kuske_full` & `theorem_gorsky_kuske_all_regular`: complete resolution
    of Strong Conjecture 1.5 and Regular Conjecture 1.4 across all degrees.
-/
import GorskyKuske.DeletionTriples

namespace GorskyKuske

open Classical

namespace BipGraph

section BasicNonRegularBraceHelpers
variable {n : Nat}

/-- In a nonempty bipartite graph, there exists a vertex achieving the minimum degree `δ(G)`. -/
theorem exists_min_deg_vertex (G : BipGraph n) (hn : 0 < n) :
    ∃ v0 : V n, G.MinDegAtLeast (G.deg v0) := by
  have haux : ∀ l : List (V n), l ≠ [] → ∃ v0 ∈ l, ∀ v ∈ l, G.deg v0 ≤ G.deg v := by
    intro l
    induction l with
    | nil => intro h; exact False.elim (h rfl)
    | cons x xs ih =>
      intro _
      cases xs with
      | nil =>
        refine ⟨x, List.mem_cons_self, fun v hv => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rw [hv]; exact Nat.le_refl _
      | cons y ys =>
        rcases ih (by simp) with ⟨v1, hv1_mem, hv1_min⟩
        by_cases hxy : G.deg x ≤ G.deg v1
        · refine ⟨x, List.mem_cons_self, fun v hv => ?_⟩
          rw [List.mem_cons] at hv
          rcases hv with rfl | hv'
          · exact Nat.le_refl _
          · exact Nat.le_trans hxy (hv1_min v hv')
        · refine ⟨v1, List.mem_cons_of_mem x hv1_mem, fun v hv => ?_⟩
          rw [List.mem_cons] at hv
          rcases hv with rfl | hv'
          · omega
          · exact hv1_min v hv'
  have hne : allV n ≠ [] := by
    intro h0
    have hl : (allV n).length = 0 := by rw [h0]; rfl
    rw [length_allV] at hl
    omega
  rcases haux (allV n) hne with ⟨v0, _, hv0⟩
  exact ⟨v0, fun v => hv0 v (mem_allV v)⟩

/-- If every vertex has degree `≥ n`, then `G` is complete bipartite `K_{n,n}`. -/
theorem isCompleteBipartite_of_minDeg_eq (G : BipGraph n) (hmin : G.MinDegAtLeast n) :
    G.IsCompleteBipartite := by
  intro a b
  exact Classical.byContradiction fun hnab => by
    have hlt : G.degA a < cardFin n (fun _ : Fin n => True) := by
      rw [degA]
      exact cardFin_strict_mono (fun _ _ => trivial) ⟨b, hnab, trivial⟩
    rw [cardFin_true] at hlt
    have hge : n ≤ G.degA a := by simpa [deg_inl] using hmin (.inl a)
    omega

/-- Every brace on `2n ≥ 6` vertices has minimum degree `δ(G) ≥ 3` (Plummer `+2` on singletons). -/
theorem brace_minDeg_ge_three (G : BipGraph n) (hb : G.IsBrace) (hn3 : 3 ≤ n) :
    G.MinDegAtLeast 3 := by
  have hext2 : G.IsMExtendable 2 := G.isBrace_two_extendable_of_n_ge_three hb hn3
  intro v
  cases v with
  | inl a =>
    have hexp := G.lemma_6_0_plummer_expansion (m := 2) (by omega) hb.1 hn3 (by omega) hext2
      (fun x => x = a) (by rw [cardFin_singleton]; omega) (by rw [cardFin_singleton]; omega)
    have heq : cardFin n (fun b => ∃ x, x = a ∧ G.adjAB x b) = G.degA a :=
      cardFin_congr (fun b => ⟨fun ⟨x, hx, hadj⟩ => hx ▸ hadj, fun hadj => ⟨a, rfl, hadj⟩⟩)
    rw [cardFin_singleton] at hexp
    rw [deg_inl]
    omega
  | inr b =>
    have hexp := G.lemma_6_0_plummer_expansion_B (m := 2) (by omega) hb.1 hn3 (by omega) hext2
      (fun y => y = b) (by rw [cardFin_singleton]; omega) (by rw [cardFin_singleton]; omega)
    have heq : cardFin n (fun a => ∃ y, y = b ∧ G.adjAB a y) = G.degB b :=
      cardFin_congr (fun a => ⟨fun ⟨y, hy, hadj⟩ => hy ▸ hadj, fun hadj => ⟨b, rfl, hadj⟩⟩)
    rw [cardFin_singleton] at hexp
    rw [deg_inr]
    omega

/-- Every brace on `2n ≥ 6` vertices is `3`-connected (`κ(G) ≥ 3`). Uses only Lean core axioms. -/
theorem brace_three_connected (G : BipGraph n) (hb : G.IsBrace) (hn3 : 3 ≤ n) :
    ∀ T : V n → Prop, G.IsVertexCut T → 3 ≤ cardV n T := by
  intro T hTcut
  exact Classical.byContradiction fun hlt => by
    have hTle : cardV n T ≤ 2 := by omega
    have hmin3 := G.brace_minDeg_ge_three hb hn3
    have hext2 := G.isBrace_two_extendable_of_n_ge_three hb hn3
    rcases G.exists_componentDecomp (fun _ => True) T with ⟨r, ⟨cd⟩⟩
    have hr2 : 2 ≤ r := ComponentDecomp.two_le_of_cut G cd hTcut
    let i0 : Fin r := ⟨0, by omega⟩
    let i1 : Fin r := ⟨1, by omega⟩
    have hi10 : i1 ≠ i0 := fun h => by
      have hv := congrArg Fin.val h; dsimp only [i0, i1] at hv; omega
    let C1 : V n → Prop := cd.CompPiece i0
    let C2 : V n → Prop := fun v => ¬ T v ∧ ¬ C1 v
    have hPart : ∀ v, C1 v ∨ C2 v ∨ T v := fun v => by
      by_cases hT : T v; exact Or.inr (Or.inr hT)
      by_cases hC : C1 v; exact Or.inl hC
      exact Or.inr (Or.inl ⟨hT, hC⟩)
    have hDisj1T : ∀ v, ¬ (C1 v ∧ T v) := fun v ⟨h1, hT⟩ => (G.compOf_subset h1).2 hT
    have hDisj12 : ∀ v, ¬ (C1 v ∧ C2 v) := fun _ ⟨h1, _, h2⟩ => h2 h1
    have hDisj2T : ∀ v, ¬ (C2 v ∧ T v) := fun _ ⟨⟨hnT, _⟩, hT⟩ => hnT hT
    have hNoEdge : ∀ u v, C1 u → C2 v → ¬ G.adj u v := fun u v hu hv hadj => by
      rcases cd.piece_closed i0 hu trivial hadj with hT | hC1
      · exact hv.1 hT
      · exact hv.2 hC1
    have hC1_ne : ∃ w, C1 w := cd.piece_nonempty i0
    have hC2_ne : ∃ w, C2 w := ⟨cd.reps i1, (cd.mem i1).2, fun hm =>
      hi10 (cd.piece_disjoint (G.compOf_mem_self (cd.mem i1).1 (cd.mem i1).2) hm)⟩
    have hTV := cardV_eq_add T
    let tA := cardFin n (fun a => T (.inl a))
    let tB := cardFin n (fun b => T (.inr b))
    have hboth : ∀ D D_other : V n → Prop,
        (∀ v, ¬ (D v ∧ D_other v)) → (∀ v, ¬ (D v ∧ T v)) →
        (∀ v, D v ∨ D_other v ∨ T v) →
        (∀ u v, D u → D_other v → ¬ G.adj u v) →
        (∃ w, D w) → (∃ w, D_other w) →
        1 ≤ cardFin n (fun a => D (.inl a)) ∧
        3 ≤ cardFin n (fun a => D (.inl a)) + tA := by
      intro D DO hDO hDT hP hNE hDne _
      have ha_pos : 1 ≤ cardFin n (fun a => D (.inl a)) := by
        rcases hDne with ⟨w, hw⟩
        cases w with
        | inl a => exact cardFin_pos_iff.mpr ⟨a, hw⟩
        | inr b =>
          have hdeg : 3 ≤ cardFin n (fun a => G.adjAB a b) := by
            simpa [deg_inr, degB] using hmin3 (.inr b)
          have hex : ∃ a, G.adjAB a b ∧ ¬ T (.inl a) := Classical.byContradiction fun hnone => by
            have hsub : cardFin n (fun a => G.adjAB a b) ≤ tA :=
              cardFin_mono (fun a hadj => Classical.byContradiction fun hnt => hnone ⟨a, hadj, hnt⟩)
            omega
          rcases hex with ⟨a, hadj, hnt⟩
          rcases hP (.inl a) with hDa | hOa | hTa
          · exact cardFin_pos_iff.mpr ⟨a, hDa⟩
          · exact False.elim (hNE (.inr b) (.inl a) hw hOa ((G.adj_inr_inl b a).mpr hadj))
          · exact False.elim (hnt hTa)
      rcases cardFin_pos_iff.mp (by omega : 0 < cardFin n (fun a => D (.inl a))) with ⟨a0, ha0⟩
      have hb_ex : ∃ b0, D (.inr b0) := by
        have hdeg : 3 ≤ cardFin n (fun b => G.adjAB a0 b) := by
          simpa [deg_inl, degA] using hmin3 (.inl a0)
        have htb_le : tB ≤ 2 := by dsimp only [tA, tB] at *; omega
        have hex : ∃ b, G.adjAB a0 b ∧ ¬ T (.inr b) := Classical.byContradiction fun hnone => by
          have hsub : cardFin n (fun b => G.adjAB a0 b) ≤ tB :=
            cardFin_mono (fun b hadj => Classical.byContradiction fun hnt => hnone ⟨b, hadj, hnt⟩)
          omega
        rcases hex with ⟨b, hadj, hnt⟩
        rcases hP (.inr b) with hDb | hOb | hTb
        · exact ⟨b, hDb⟩
        · exact False.elim (hNE (.inl a0) (.inr b) ha0 hOb ((G.adj_inl_inr a0 b).mpr hadj))
        · exact False.elim (hnt hTb)
      rcases hb_ex with ⟨b0, hb0⟩
      have hdegB : 3 ≤ cardFin n (fun a => G.adjAB a b0) := by
        simpa [deg_inr, degB] using hmin3 (.inr b0)
      have hsub : cardFin n (fun a => G.adjAB a b0) ≤
          cardFin n (fun a => D (.inl a) ∨ T (.inl a)) := by
        apply cardFin_mono
        intro a hadj
        rcases hP (.inl a) with hDa | hOa | hTa
        · exact Or.inl hDa
        · exact False.elim (hNE (.inr b0) (.inl a) hb0 hOa ((G.adj_inr_inl b0 a).mpr hadj))
        · exact Or.inr hTa
      have hdisj := cardFin_union_disjoint (P := fun a => D (.inl a)) (Q := fun a => T (.inl a))
        (fun a ⟨hD, hT⟩ => hDT (.inl a) ⟨hD, hT⟩)
      dsimp only [tA] at *
      omega
    have h1 := hboth C1 C2 hDisj12 hDisj1T hPart hNoEdge hC1_ne hC2_ne
    have h2 := hboth C2 C1 (fun v ⟨h2, h1⟩ => hDisj12 v ⟨h1, h2⟩) hDisj2T
      (fun v => (hPart v).elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim Or.inl (fun h => Or.inr (Or.inr h))))
      (fun u v hu hv hadj => hNoEdge v u hv hu (G.adj_symm hadj)) hC2_ne hC1_ne
    have hpartA : cardFin n (fun a => C1 (.inl a)) +
        cardFin n (fun a => C2 (.inl a)) + tA = n := by
      have h12 := cardFin_union_disjoint (fun a => hDisj12 (.inl a))
      have h12T := cardFin_union_disjoint (P := fun a => C1 (.inl a) ∨ C2 (.inl a)) (Q := fun a => T (.inl a))
        (fun a ⟨h, hT⟩ => h.elim (fun h1 => hDisj1T (.inl a) ⟨h1, hT⟩) (fun h2 => hDisj2T (.inl a) ⟨h2, hT⟩))
      have hcov : cardFin n (fun a => (C1 (.inl a) ∨ C2 (.inl a)) ∨ T (.inl a)) = n :=
        (cardFin_congr (fun a => ⟨fun _ => trivial, fun _ =>
          (hPart (.inl a)).elim (fun h => Or.inl (Or.inl h)) (fun h => h.elim (fun h2 => Or.inl (Or.inr h2)) Or.inr)⟩)).trans
          (cardFin_true n)
      dsimp only [tA] at *; omega
    have hpartB : cardFin n (fun b => C1 (.inr b)) +
        cardFin n (fun b => C2 (.inr b)) + tB = n := by
      have h12 := cardFin_union_disjoint (fun b => hDisj12 (.inr b))
      have h12T := cardFin_union_disjoint (P := fun b => C1 (.inr b) ∨ C2 (.inr b)) (Q := fun b => T (.inr b))
        (fun b ⟨h, hT⟩ => h.elim (fun h1 => hDisj1T (.inr b) ⟨h1, hT⟩) (fun h2 => hDisj2T (.inr b) ⟨h2, hT⟩))
      have hcov : cardFin n (fun b => (C1 (.inr b) ∨ C2 (.inr b)) ∨ T (.inr b)) = n :=
        (cardFin_congr (fun b => ⟨fun _ => trivial, fun _ =>
          (hPart (.inr b)).elim (fun h => Or.inl (Or.inl h)) (fun h => h.elim (fun h2 => Or.inl (Or.inr h2)) Or.inr)⟩)).trans
          (cardFin_true n)
      dsimp only [tB] at *; omega
    have hexp1 := G.lemma_6_0_plummer_expansion (m := 2) (by omega) hb.1 hn3 (by omega) hext2
      (fun a => C1 (.inl a)) h1.1 (by omega)
    have hNB1 : cardFin n (fun b => ∃ a, C1 (.inl a) ∧ G.adjAB a b) ≤
        cardFin n (fun b => C1 (.inr b)) + tB := by
      have hsub : cardFin n (fun b => ∃ a, C1 (.inl a) ∧ G.adjAB a b) ≤
          cardFin n (fun b => C1 (.inr b) ∨ T (.inr b)) := by
        apply cardFin_mono
        rintro b ⟨a, ha, hadj⟩
        rcases hPart (.inr b) with hDb | hOb | hTb
        · exact Or.inl hDb
        · exact False.elim (hNoEdge (.inl a) (.inr b) ha hOb ((G.adj_inl_inr a b).mpr hadj))
        · exact Or.inr hTb
      have hdisj := cardFin_union_disjoint (P := fun b => C1 (.inr b)) (Q := fun b => T (.inr b))
        (fun b ⟨hC, hT⟩ => hDisj1T (.inr b) ⟨hC, hT⟩)
      dsimp only [tB] at *; omega
    have hexp2 := G.lemma_6_0_plummer_expansion (m := 2) (by omega) hb.1 hn3 (by omega) hext2
      (fun a => C2 (.inl a)) h2.1 (by omega)
    have hNB2 : cardFin n (fun b => ∃ a, C2 (.inl a) ∧ G.adjAB a b) ≤
        cardFin n (fun b => C2 (.inr b)) + tB := by
      have hsub : cardFin n (fun b => ∃ a, C2 (.inl a) ∧ G.adjAB a b) ≤
          cardFin n (fun b => C2 (.inr b) ∨ T (.inr b)) := by
        apply cardFin_mono
        rintro b ⟨a, ha, hadj⟩
        rcases hPart (.inr b) with hDb | hOb | hTb
        · exact False.elim (hNoEdge (.inr b) (.inl a) hDb ha ((G.adj_inr_inl b a).mpr hadj))
        · exact Or.inl hOb
        · exact Or.inr hTb
      have hdisj := cardFin_union_disjoint (P := fun b => C2 (.inr b)) (Q := fun b => T (.inr b))
        (fun b ⟨hC, hT⟩ => hDisj2T (.inr b) ⟨hC, hT⟩)
      dsimp only [tB] at *; omega
    dsimp only [tA, tB] at *
    omega

end BasicNonRegularBraceHelpers

section NonRegularFullConnectivity
variable {n : Nat}

/-- Auxiliary `T ⊆ B` proof eliminating a minimum `(δ - 1)`-cut in any cycle-conformal
brace with `δ(G) ≥ 5`. Uses `exact_partition_lemma_gen` (`bonus = 0`), Two-Side Cycle Gluing,
and an exhaustive high-degree vs bounded-degree branch split. Uses only Lean core axioms. -/
private theorem theorem_no_onesided_cut_minDeg_sub_one_B (G : BipGraph n) {δ : Nat}
    (hb : G.IsBrace) (hδ : 5 ≤ δ) (hmin : G.MinDegAtLeast δ) (hconf : G.IsCycleConformal)
    (hκ : G.HasConnectivity (δ - 1))
    {C1 T : V n → Prop} (hatom : G.IsAtom (δ - 1) C1 T)
    (hTB : ∀ a, ¬ T (.inl a)) : False := by
  let k := δ - 1
  have hk4 : 4 ≤ k := by dsimp only [k]; omega
  have hk_succ : k + 1 = δ := by dsimp only [k]; omega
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
  have hC1_conn : G.ConnectedIn C1' := cd.piece_connected i0
  have hD2_conn : G.ConnectedIn (cd.CompPiece i1) := cd.piece_connected i1
  have hD2_C2 : ∀ v, cd.CompPiece i1 v → C2 v := fun v hv =>
    ⟨(G.compOf_subset hv).2, fun hv1 => hi10 (cd.piece_disjoint hv hv1)⟩
  have hC1_ne : ∃ w, C1' w := cd.piece_nonempty i0
  have hC2_ne : ∃ w, C2 w := ⟨cd.reps i1, hD2_C2 _ (G.compOf_mem_self (cd.mem i1).1 (cd.mem i1).2)⟩
  have hbnd1 := G.closed_piece_bounds_of_minDeg hb (by omega) hmin (by omega : cardV n T ≤ k) (by omega : k + 1 ≤ δ)
    hDisj1T hDisj12 hDisj2T hPart hNoEdge hC1_ne hC2_ne
  have hbnd2 := G.closed_piece_bounds_of_minDeg hb (by omega) hmin (by omega : cardV n T ≤ k) (by omega : k + 1 ≤ δ)
    hDisj2T (fun v ⟨h2, h1⟩ => hDisj12 v ⟨h1, h2⟩) hDisj1T
    (fun v => (hPart v).elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim Or.inl (fun h => Or.inr (Or.inr h))))
    (fun u v hu hv hadj => hNoEdge v u hv hu (G.adj_symm hadj)) hC2_ne hC1_ne
  have hTA0 : cardFin n (fun a => T (.inl a)) = 0 := cardFin_eq_zero_iff.mpr hTB
  have hTBk : cardFin n (fun b => T (.inr b)) = k := by have := cardV_eq_add T; omega
  let c1 := cardFin n (fun a => C1' (.inl a)) - cardFin n (fun b => C1' (.inr b))
  have hc1_ge2 : 2 ≤ c1 := by omega
  have hc1_le : c1 + 2 ≤ k := by omega
  have hc1_eq : cardFin n (fun b => C1' (.inr b)) + c1 = cardFin n (fun a => C1' (.inl a)) := by omega
  have hkC1 : k + 1 ≤ cardV n C1' := by omega
  have hkC2 : k + 1 ≤ cardV n C2 := by omega
  have hmin_touch : ∀ t, T t → ∀ j : Fin r, ∃ u, cd.CompPiece j u ∧ G.adj t u :=
    G.min_cut_touches_every_component hκ cd hTcard hr2
  have hC1_touch' : ∀ t, T t → ∀ u, C1' u → ∃ v, C1' v ∧ G.ReachIn C1' u v ∧ G.adj t v := fun t ht u hu => by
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
      (∃ p1 : List (V n), G.IsSimplePathIn (fun v => C1' v ∨ S1 v) p1 x y ∧ 3 ≤ p1.length ∧ ∀ s, S1 s → s ∈ p1) →
      (∃ p2 : List (V n), G.IsSimplePathIn (fun v => C2 v ∨ S2 v) p2 x y ∧ 3 ≤ p2.length ∧ ∀ s, S2 s → s ∈ p2) →
      cardFin n (fun a => C1' (.inl a)) + 1 = cardFin n (fun b => C1' (.inr b)) + cardV n S1 := by
    intro S1 S2 x y hS1T hS2T hScov hxy hSinter ⟨p1, hp1, hp1_l, hp1_c⟩ ⟨p2, hp2, hp2_l, hp2_c⟩
    have hb := (G.glue_two_side_cycle_balance hconf hPart hDisj12 hDisj1T hDisj2T hNoEdge
      hS1T hS2T hScov hxy hSinter hp1 hp1_l hp1_c hp2 hp2_l hp2_c).2.1
      ⟨hpartB_all (hS1T x (hSinter x |>.mpr (Or.inl rfl)).1),
       hpartB_all (hS1T y (hSinter y |>.mpr (Or.inr rfl)).1)⟩
    have hS1B := hcard_B_eq hS1T
    omega
  have hpath_C1 : ∀ (S1 : V n → Prop) (hS1T : ∀ v, S1 v → T v) (x y : V n)
      (hx : S1 x) (hy : S1 y) (hxy : x ≠ y) (h3 : 3 ≤ cardV n S1)
      (hdeg1 : ∀ w, S1 w → w ≠ x → w ≠ y →
        cardV n S1 - 1 ≤ cardV n (fun u => C1' u ∧ G.adj w u) + cardV n (fun u => S1 u ∧ G.adj w u)),
      ∃ p1 : List (V n), G.IsSimplePathIn (fun v => C1' v ∨ S1 v) p1 x y ∧ 3 ≤ p1.length ∧ ∀ s, S1 s → s ∈ p1 :=
    fun S1 hS1T x y hx hy hxy h3 hdeg1 =>
      G.universal_k_cut_path_extension hκ hk4 hTcard hDisj1T hDisj12 hDisj2T hPart hNoEdge
        hC2_ne hkC1 hC1_touch' hS1T hx hy hxy h3 hdeg1
  have hpath_C2 : ∀ (S2 : V n → Prop) (hS2T : ∀ v, S2 v → T v) (x y : V n)
      (hx : S2 x) (hy : S2 y) (hxy : x ≠ y) (h3 : 3 ≤ cardV n S2)
      (hdeg2 : ∀ w, S2 w → w ≠ x → w ≠ y →
        cardV n S2 - 1 ≤ cardV n (fun u => C2 u ∧ G.adj w u) + cardV n (fun u => S2 u ∧ G.adj w u)),
      ∃ p2 : List (V n), G.IsSimplePathIn (fun v => C2 v ∨ S2 v) p2 x y ∧ 3 ≤ p2.length ∧ ∀ s, S2 s → s ∈ p2 := by
    intro S2 hS2T x y hx hy hxy h3 hdeg2
    exact G.universal_k_cut_path_extension hκ hk4 hTcard hDisj2T
      (fun v ⟨h2, h1⟩ => hDisj12 v ⟨h1, h2⟩) hDisj1T
      (fun v => (hPart v).elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim Or.inl (fun h => Or.inr (Or.inr h))))
      (fun u v hu hv hadj => hNoEdge v u hv hu (G.adj_symm hadj))
      hC1_ne hkC2 hC2_touch' hS2T hx hy hxy h3 hdeg2
  have hear_C1 : ∀ {x y : V n}, T x → T y → x ≠ y →
      ∃ p1 : List (V n), G.IsSimplePathIn (fun v => C1' v ∨ v = x ∨ v = y) p1 x y ∧
        3 ≤ p1.length ∧ ∀ s, (s = x ∨ s = y) → s ∈ p1 := by
    intro x y hxT hyT hxy
    rcases hmin_touch x hxT i0 with ⟨ux, hux, hadjx⟩
    rcases hmin_touch y hyT i0 with ⟨uy, huy, hadjy⟩
    rcases single_ear_path G C1' hC1_conn hxy (fun h => hDisj1T x ⟨h, hxT⟩) (fun h => hDisj1T y ⟨h, hyT⟩)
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
    rcases single_ear_path G (cd.CompPiece i1) hD2_conn hxy
      (fun h => (hD2_C2 x h).1 hxT) (fun h => (hD2_C2 y h).1 hyT)
      hux huy hadjx (G.adj_symm hadjy) with ⟨p2, hp2, hp2_l, _⟩
    exact ⟨p2, G.isSimplePathIn_mono (fun v hv => hv.elim (fun h => Or.inl (hD2_C2 v h)) Or.inr) hp2,
      hp2_l, fun s hs => hs.elim
        (fun h => h ▸ mem_of_firstOpt_eq ((bip_firstOpt_eq p2).symm.trans hp2.2.2.1))
        (fun h => h ▸ mem_of_lastOpt_eq ((bip_lastOpt_eq p2).symm.trans hp2.2.2.2.1))⟩
  -- Apply Exact Partition Lemma with `bonus = 0` (`k + 1 + 0 ≤ δ`).
  rcases G.exact_partition_lemma_gen hmin (by omega : 0 ≤ 1) (by omega : k + 1 + 0 ≤ δ)
    hPart hDisj12 hDisj1T hDisj2T hNoEdge hTcard with
    ⟨M1, M2, hM1T, hM2T, hMpart, hMdisj, hM1_deg, hM2_deg⟩
  have hT_indep : ∀ w u, T w → T u → ¬ G.adj w u := by
    intro w u hw hu hadj
    cases w with
    | inl a => exact hTB a hw
    | inr b => cases u with
      | inl a' => exact hTB a' hu
      | inr b' => exact G.adj_inr_inr b b' hadj
  have hM1_d1 : ∀ w, M1 w → cardV n M1 ≤ cardV n (fun u => C1' u ∧ G.adj w u) := by
    intro w hw
    have h1 := hM1_deg w hw
    have hz : cardV n (fun u => M1 u ∧ G.adj w u) = 0 :=
      cardV_eq_zero_iff.mpr (fun u ⟨hu, hadj⟩ => hT_indep w u (hM1T w hw) (hM1T u hu) hadj)
    omega
  have hM2_d2 : ∀ w, M2 w → cardV n M2 ≤ cardV n (fun u => C2 u ∧ G.adj w u) := by
    intro w hw
    have h2 := hM2_deg w hw
    have hz : cardV n (fun u => M2 u ∧ G.adj w u) = 0 :=
      cardV_eq_zero_iff.mpr (fun u ⟨hu, hadj⟩ => hT_indep w u (hM2T w hw) (hM2T u hu) hadj)
    omega
  have hd1_add_d2 : ∀ w, T w →
      δ ≤ cardV n (fun u => C1' u ∧ G.adj w u) + cardV n (fun u => C2 u ∧ G.adj w u) := by
    intro w hw
    have hsum := G.cardV_partition_three hDisj12 hDisj1T hDisj2T hPart w
    have hzt : cardV n (fun u => T u ∧ G.adj w u) = 0 :=
      cardV_eq_zero_iff.mpr (fun u ⟨hu, hadj⟩ => hT_indep w u hw hu hadj)
    have hmw := hmin w
    omega
  let m := cardV n M1
  have hm_sum : m + cardV n M2 = k := by
    have hu := cardV_union_disjoint hMdisj
    have hT_eq_k : cardV n T = k := hTcard
    have hc : cardV n (fun v => M1 v ∨ M2 v) = k := by
      rw [← hT_eq_k]; exact cardV_congr (fun v => (hMpart v).symm)
    omega
  -- Pin `m = c1` cleanly via gluing on `(M1, M2)`.
  have hm_eq_c1 : m = c1 := by
    by_cases hm0 : m = 0
    · rcases two_distinct_of_card_ge_two (by omega : 2 ≤ cardV n T) with ⟨x, y, hxT, hyT, hxy⟩
      have hM2_all : ∀ w, T w → M2 w := fun w hwT => (hMpart w).mp hwT |>.elim
        (fun h1 => False.elim (by have := cardV_pos_iff.mpr ⟨w, h1⟩; dsimp only [m] at hm0; omega)) id
      let S1 : V n → Prop := fun v => v = x ∨ v = y
      have hS1_2 : cardV n S1 = 2 := by
        have hu := cardV_union_disjoint (P := fun v => v = x) (Q := fun v => v = y)
          (fun _ ⟨e1, e2⟩ => hxy (e1.symm.trans e2))
        rw [cardV_singleton, cardV_singleton] at hu; exact hu
      have heq := hglue_B S1 T x y
        (fun _ h => h.elim (fun e => e ▸ hxT) (fun e => e ▸ hyT)) (fun _ h => h)
        (fun v => ⟨fun hT => Or.inr hT, fun h => h.elim (fun hs => hs.elim (fun e => e ▸ hxT) (fun e => e ▸ hyT)) id⟩)
        hxy (fun v => ⟨fun h => h.1, fun h => ⟨h, h.elim (fun e => e ▸ hxT) (fun e => e ▸ hyT)⟩⟩)
        (hear_C1 hxT hyT hxy)
        (hpath_C2 T (fun _ h => h) x y hxT hyT hxy (by omega) (fun w hw _ _ => by
          have h2 := hM2_d2 w (hM2_all w hw); omega))
      omega
    · by_cases hmk : m = k
      · rcases two_distinct_of_card_ge_two (by omega : 2 ≤ cardV n T) with ⟨x, y, hxT, hyT, hxy⟩
        have hM1_all : ∀ w, T w → M1 w := fun w hwT => (hMpart w).mp hwT |>.elim id
          (fun h2 => False.elim (by have := cardV_pos_iff.mpr ⟨w, h2⟩; omega))
        let S2 : V n → Prop := fun v => v = x ∨ v = y
        have heq := hglue_B T S2 x y
          (fun _ h => h) (fun _ h => h.elim (fun e => e ▸ hxT) (fun e => e ▸ hyT))
          (fun v => ⟨fun hT => Or.inl hT, fun h => h.elim id (fun hs => hs.elim (fun e => e ▸ hxT) (fun e => e ▸ hyT))⟩)
          hxy (fun v => ⟨fun h => h.2, fun h => ⟨h.elim (fun e => e ▸ hxT) (fun e => e ▸ hyT), h⟩⟩)
          (hpath_C1 T (fun _ h => h) x y hxT hyT hxy (by omega) (fun w hw _ _ => by
            have h1 := hM1_d1 w (hM1_all w hw); omega))
          (hear_C2 hxT hyT hxy)
        omega
      · rcases cardV_pos_iff.mp (by omega : 0 < cardV n M1) with ⟨x, hx1⟩
        rcases cardV_pos_iff.mp (by omega : 0 < cardV n M2) with ⟨y, hy2⟩
        have hxy : x ≠ y := fun e => hMdisj x ⟨hx1, e ▸ hy2⟩
        let S1 : V n → Prop := fun v => M1 v ∨ v = y
        let S2 : V n → Prop := fun v => M2 v ∨ v = x
        have hS1_c : cardV n S1 = m + 1 := by
          have hu := cardV_union_disjoint (P := M1) (Q := fun v => v = y) (fun _ ⟨h1, e⟩ => hMdisj y ⟨e ▸ h1, hy2⟩)
          rw [cardV_singleton] at hu; dsimp only [S1, m]; omega
        have hS2_c : cardV n S2 = (k - m) + 1 := by
          have hu := cardV_union_disjoint (P := M2) (Q := fun v => v = x) (fun _ ⟨h2, e⟩ => hMdisj x ⟨hx1, e ▸ h2⟩)
          rw [cardV_singleton] at hu; dsimp only [S2]; omega
        have hp1 : ∃ p1 : List (V n), G.IsSimplePathIn (fun v => C1' v ∨ S1 v) p1 x y ∧
            3 ≤ p1.length ∧ ∀ s, S1 s → s ∈ p1 := by
          by_cases hm1 : m = 1
          · rcases unique_of_card_eq_one hm1 with ⟨x', hx', hx'_u⟩
            have hxx : x' = x := (hx'_u x hx1).symm
            subst x'
            rcases hear_C1 (hM1T x hx1) (hM2T y hy2) hxy with ⟨p1, hp1, hp1_l, hp1_c⟩
            have hsub : ∀ v, (v = x ∨ v = y) ↔ S1 v := fun v =>
              ⟨fun h => h.elim (fun e => Or.inl (e ▸ hx1)) Or.inr, fun h => h.elim (fun h1 => Or.inl (hx'_u v h1)) Or.inr⟩
            exact ⟨p1, G.isSimplePathIn_mono (fun v hv => hv.elim Or.inl (fun h => Or.inr ((hsub v).mp h))) hp1,
              hp1_l, fun s hs => hp1_c s ((hsub s).mpr hs)⟩
          · exact hpath_C1 S1 (fun _ h => h.elim (hM1T _) (fun e => e ▸ hM2T y hy2)) x y
              (Or.inl hx1) (Or.inr rfl) hxy (by omega)
              (fun w hw _ hwy => by
                have hw1 : M1 w := hw.elim id (fun e => False.elim (hwy e))
                have h1 := hM1_d1 w hw1
                omega)
        have hp2 : ∃ p2 : List (V n), G.IsSimplePathIn (fun v => C2 v ∨ S2 v) p2 x y ∧
            3 ≤ p2.length ∧ ∀ s, S2 s → s ∈ p2 := by
          by_cases hm2 : cardV n M2 = 1
          · rcases unique_of_card_eq_one hm2 with ⟨y', hy', hy'_u⟩
            have hyy : y' = y := (hy'_u y hy2).symm
            subst y'
            rcases hear_C2 (hM1T x hx1) (hM2T y hy2) hxy with ⟨p2, hp2, hp2_l, hp2_c⟩
            have hsub : ∀ v, (v = x ∨ v = y) ↔ S2 v := fun v =>
              ⟨fun h => h.elim Or.inr (fun e => Or.inl (e ▸ hy2)), fun h => h.elim (fun h2 => Or.inr (hy'_u v h2)) Or.inl⟩
            exact ⟨p2, G.isSimplePathIn_mono (fun v hv => hv.elim Or.inl (fun h => Or.inr ((hsub v).mp h))) hp2,
              hp2_l, fun s hs => hp2_c s ((hsub s).mpr hs)⟩
          · exact hpath_C2 S2 (fun _ h => h.elim (hM2T _) (fun e => e ▸ hM1T x hx1)) x y
              (Or.inr rfl) (Or.inl hy2) hxy (by omega)
              (fun w hw hwx _ => by
                have hw2 : M2 w := hw.elim id (fun e => False.elim (hwx e))
                have h2 := hM2_d2 w hw2
                omega)
        have heq := hglue_B S1 S2 x y
          (fun _ h => h.elim (hM1T _) (fun e => e ▸ hM2T y hy2))
          (fun _ h => h.elim (hM2T _) (fun e => e ▸ hM1T x hx1))
          (fun v => ⟨fun hT => (hMpart v).mp hT |>.elim (fun h1 => Or.inl (Or.inl h1)) (fun h2 => Or.inr (Or.inl h2)),
            fun h => h.elim (fun hs => hs.elim (hM1T _) (fun e => e ▸ hM2T y hy2))
              (fun hs => hs.elim (hM2T _) (fun e => e ▸ hM1T x hx1))⟩)
          hxy
          (fun v => ⟨by rintro ⟨h1 | rfl, h2 | rfl⟩; exact False.elim (hMdisj v ⟨h1, h2⟩); exact Or.inl rfl; exact Or.inr rfl; exact Or.inr rfl,
            by rintro (rfl | rfl); exact ⟨Or.inl hx1, Or.inr rfl⟩; exact ⟨Or.inr rfl, Or.inl hy2⟩⟩)
          hp1 hp2
        omega
  -- Now split on whether some `z ∈ T` sends at least `c1 + 1` edges into `C1'`.
  by_cases hhigh : ∃ z, T z ∧ c1 + 1 ≤ cardV n (fun u => C1' u ∧ G.adj z u)
  · rcases hhigh with ⟨z, hzT, hz_deg⟩
    have hM2_ge2 : 2 ≤ cardV n M2 := by omega
    rcases cardV_pos_iff.mp (by omega : 0 < cardV n M2) with ⟨y0, hy0_M2⟩
    let pre : List (V n) :=
      if M1 z then y0 :: listOfPred (allV n) (fun v => M1 v ∧ v ≠ z)
      else listOfPred (allV n) M1
    have hpre_nd : pre.Nodup := by
      dsimp only [pre]
      split
      · refine List.nodup_cons.mpr ⟨fun hm => ?_, nodup_listOfPred (nodup_allV n) _⟩
        rw [mem_listOfPred] at hm
        exact hMdisj y0 ⟨hm.2.1, hy0_M2⟩
      · exact nodup_listOfPred (nodup_allV n) _
    have hpre_len : pre.length = c1 := by
      dsimp only [pre]
      by_cases hzM1 : M1 z
      · simp only [hzM1, ite_true, List.length_cons, length_listOfPred]
        have hsp := cardV_add_compl M1 (fun v => v = z)
        have h1 : cardV n (fun v => M1 v ∧ v = z) = 1 := by
          rw [← cardV_singleton z]
          exact cardV_congr (fun v => ⟨fun ⟨_, he⟩ => he, fun he => ⟨he ▸ hzM1, he⟩⟩)
        have h2 : cardV n (fun v => M1 v ∧ ¬ (v = z)) = listCard (allV n) (fun v => M1 v ∧ v ≠ z) := rfl
        have hm_eq' : cardV n M1 = c1 := hm_eq_c1
        omega
      · simp only [hzM1, ite_false, length_listOfPred]
        have hc : listCard (allV n) M1 = cardV n M1 := rfl
        have hm_eq' : cardV n M1 = c1 := hm_eq_c1
        omega
    have hpre_nz : z ∉ pre := by
      dsimp only [pre]
      by_cases hzM1 : M1 z
      · simp only [hzM1, ite_true, List.mem_cons]
        rintro (heq | hm')
        · exact hMdisj z ⟨hzM1, heq ▸ hy0_M2⟩
        · rw [mem_listOfPred] at hm'; exact hm'.2.2 rfl
      · simp only [hzM1, ite_false, mem_listOfPred]
        intro hm; exact hm.2
    have hpre_T : ∀ v ∈ pre, T v := by
      intro v hv
      dsimp only [pre] at hv
      by_cases hzM1 : M1 z
      · simp only [hzM1, ite_true, List.mem_cons] at hv
        rcases hv with heq | hv'
        · exact heq ▸ hM2T y0 hy0_M2
        · rw [mem_listOfPred] at hv'; exact hM1T v hv'.2.1
      · simp only [hzM1, ite_false, mem_listOfPred] at hv
        exact hM1T v hv.2
    have hpre_M1 : ∀ j (hj : j < pre.length), 1 ≤ j → M1 (pre[j]'hj) := by
      intro j hj hj1
      dsimp only [pre] at hj ⊢
      by_cases hzM1 : M1 z
      · simp only [hzM1, ite_true] at hj ⊢
        cases j with
        | zero => omega
        | succ j' =>
          have hj'_lt : j' < (listOfPred (allV n) (fun v => M1 v ∧ v ≠ z)).length := by
            simp only [List.length_cons] at hj; omega
          have hmem : (listOfPred (allV n) (fun v => M1 v ∧ v ≠ z))[j']'hj'_lt ∈
              listOfPred (allV n) (fun v => M1 v ∧ v ≠ z) := List.getElem_mem _
          rw [mem_listOfPred] at hmem
          exact hmem.2.1
      · simp only [hzM1, ite_false] at hj ⊢
        have hmem : (listOfPred (allV n) M1)[j]'hj ∈ listOfPred (allV n) M1 := List.getElem_mem _
        rw [mem_listOfPred] at hmem
        exact hmem.2
    let xs := pre ++ [z]
    have hxs_nd : xs.Nodup :=
      List.nodup_append.mpr ⟨hpre_nd, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
        fun a ha b hb hab => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; subst b; subst a; exact hpre_nz ha⟩
    have hxs_len : xs.length = c1 + 1 := by simp [xs, hpre_len]
    have hxs_T : ∀ x ∈ xs, T x := fun x hx => by
      rcases List.mem_append.mp hx with hp | hz
      · exact hpre_T x hp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; exact hz ▸ hzT
    have hxs_deg : ∀ i : Fin xs.length, 2 ≤ i.1 →
        i.1 + 1 ≤ cardV n (fun u => C1' u ∧ G.adj (xs[i.1]'i.2) u) := by
      intro ⟨i, hi⟩ hi2
      change 2 ≤ i at hi2
      rw [hxs_len] at hi
      by_cases hic : i < c1
      · have hlt_pre : i < pre.length := by rw [hpre_len]; exact hic
        have hget : xs[i]'(by rw [hxs_len]; omega) = pre[i]'hlt_pre := List.getElem_append_left hlt_pre
        rw [hget]
        have h1 := hM1_d1 _ (hpre_M1 i hlt_pre (by omega))
        have hm_eq' : cardV n M1 = c1 := hm_eq_c1
        exact Nat.le_trans (by omega : i + 1 ≤ cardV n M1) h1
      · have hie : i = c1 := by omega
        have hget : xs[i]'(by rw [hxs_len]; omega) = z := by
          have hlt : pre.length ≤ i := by rw [hpre_len]; omega
          have hlt2 : i < (pre ++ [z]).length := by simp [hpre_len]; omega
          have heq := @List.getElem_append_right (V n) pre [z] i hlt hlt2
          have hidx0 : i - pre.length = 0 := by rw [hpre_len]; omega
          simpa [xs, hidx0] using heq
        rw [hget]; exact Nat.le_trans (by omega) hz_deg
    exact G.atom_one_sided_cyclability_contradiction hconf hκ hk4
      ⟨hTcut, hTcard, ⟨r, cd, i0, rfl⟩, hmin_atom⟩ hkC1 hTB hc1_ge2 hc1_eq
      xs hxs_nd hxs_len hxs_T hxs_deg
  · have hall_d1_le : ∀ z, T z → cardV n (fun u => C1' u ∧ G.adj z u) ≤ c1 := fun z hzT =>
      Classical.byContradiction fun hlt => hhigh ⟨z, hzT, by omega⟩
    have hall_d2_ge : ∀ z, T z → (k - c1) + 1 ≤ cardV n (fun u => C2 u ∧ G.adj z u) := fun z hzT => by
      have hsum := hd1_add_d2 z hzT
      have hle := hall_d1_le z hzT
      omega
    have hM1_ge2 : 2 ≤ cardV n M1 := by dsimp only [m] at *; omega
    have hM2_ge2 : 2 ≤ cardV n M2 := by omega
    rcases two_distinct_of_card_ge_two hM1_ge2 with ⟨u, x, hu1, hx1, hux⟩
    rcases cardV_pos_iff.mp (by omega : 0 < cardV n M2) with ⟨y, hy2⟩
    have huy : u ≠ y := fun e => hMdisj u ⟨hu1, e ▸ hy2⟩
    have hxy : x ≠ y := fun e => hMdisj x ⟨hx1, e ▸ hy2⟩
    let S1 : V n → Prop := fun v => (M1 v ∧ v ≠ u) ∨ v = y
    let S2 : V n → Prop := fun v => M2 v ∨ v = u ∨ v = x
    have hS1T : ∀ v, S1 v → T v := fun v hv => hv.elim (fun h => hM1T v h.1) (fun e => e ▸ hM2T y hy2)
    have hS2T : ∀ v, S2 v → T v := fun v hv =>
      hv.elim (hM2T v) (fun h => h.elim (fun e => e ▸ hM1T u hu1) (fun e => e ▸ hM1T x hx1))
    have hScov : ∀ v, T v ↔ S1 v ∨ S2 v := by
      intro v
      constructor
      · intro hv
        rcases (hMpart v).mp hv with hv1 | hv2
        · by_cases hvu : v = u
          · exact Or.inr (Or.inr (Or.inl hvu))
          · exact Or.inl (Or.inl ⟨hv1, hvu⟩)
        · exact Or.inr (Or.inl hv2)
      · exact fun h => h.elim (hS1T v) (hS2T v)
    have hSinter : ∀ v, S1 v ∧ S2 v ↔ v = x ∨ v = y := by
      intro v
      constructor
      · rintro ⟨⟨hv1, hvu⟩ | hvy, hv2 | hvu' | hvx⟩
        · exact False.elim (hMdisj v ⟨hv1, hv2⟩)
        · exact False.elim (hvu hvu')
        · exact Or.inl hvx
        · exact Or.inr hvy
        · exact False.elim (hMdisj v ⟨hvu' ▸ hu1, hvy ▸ hy2⟩)
        · exact False.elim (hMdisj v ⟨hvx ▸ hx1, hvy ▸ hy2⟩)
      · rintro (rfl | rfl)
        · exact ⟨Or.inl ⟨hx1, hux.symm⟩, Or.inr (Or.inr rfl)⟩
        · exact ⟨Or.inr rfl, Or.inl hy2⟩
    have hS1_card : cardV n S1 = c1 := by
      have hdisj : ∀ v, ¬ ((M1 v ∧ v ≠ u) ∧ v = y) := fun v ⟨⟨h1, _⟩, e⟩ => hMdisj y ⟨e ▸ h1, hy2⟩
      have hu_d := cardV_union_disjoint hdisj
      have hsp := cardV_add_compl M1 (fun v => v = u)
      have h1 : cardV n (fun v => M1 v ∧ v = u) = 1 := by
        rw [← cardV_singleton u]
        exact cardV_congr (fun v => ⟨fun ⟨_, e⟩ => e, fun e => ⟨e ▸ hu1, e⟩⟩)
      rw [cardV_singleton] at hu_d
      have hc : cardV n (fun v => M1 v ∧ ¬ (v = u)) = cardV n (fun v => M1 v ∧ v ≠ u) := rfl
      dsimp only [S1, m] at *; omega
    have hS2_card : cardV n S2 = (k - c1) + 2 := by
      have hux_d : ∀ v, ¬ (v = u ∧ v = x) := fun _ ⟨e1, e2⟩ => hux (e1.symm.trans e2)
      have hdisj : ∀ v, ¬ (M2 v ∧ (v = u ∨ v = x)) := by
        rintro v ⟨h2, e | e⟩
        · exact hMdisj v ⟨e ▸ hu1, h2⟩
        · exact hMdisj v ⟨e ▸ hx1, h2⟩
      have hu12 := cardV_union_disjoint hdisj
      have hu_ux := cardV_union_disjoint hux_d
      rw [cardV_singleton, cardV_singleton] at hu_ux
      dsimp only [S2]; omega
    have hp1 : ∃ p1 : List (V n), G.IsSimplePathIn (fun v => C1' v ∨ S1 v) p1 x y ∧
        3 ≤ p1.length ∧ ∀ s, S1 s → s ∈ p1 := by
      by_cases hc2 : c1 = 2
      · have hS1_pair : ∀ v, S1 v ↔ v = x ∨ v = y := by
          intro v
          constructor
          · rintro (⟨hv1, hvu⟩ | rfl)
            · have hv_ne : v ≠ y := fun e => hMdisj y ⟨e ▸ hv1, hy2⟩
              exact Or.inl (Classical.byContradiction fun hvx => by
                have h3 : 3 ≤ cardV n M1 := by
                  have hlt : cardV n (fun w => w = u ∨ w = x) < cardV n M1 := by
                    apply cardV_strict_mono
                    · rintro w (rfl | rfl) <;> assumption
                    · exact ⟨v, fun h => h.elim hvu hvx, hv1⟩
                  have hu_ux := cardV_union_disjoint (P := fun w => w = u) (Q := fun w => w = x)
                    (fun _ ⟨e1, e2⟩ => hux (e1.symm.trans e2))
                  rw [cardV_singleton, cardV_singleton] at hu_ux; omega
                dsimp only [m] at *; omega)
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact Or.inl ⟨hx1, hux.symm⟩
            · exact Or.inr rfl
        rcases hear_C1 (hS1T x (Or.inl ⟨hx1, hux.symm⟩)) (hS1T y (Or.inr rfl)) hxy with
          ⟨p1, hp1, hp1_l, hp1_c⟩
        exact ⟨p1, G.isSimplePathIn_mono (fun v hv => hv.elim Or.inl (fun h => Or.inr ((hS1_pair v).mpr h))) hp1,
          hp1_l, fun s hs => hp1_c s ((hS1_pair s).mp hs)⟩
      · exact hpath_C1 S1 hS1T x y (Or.inl ⟨hx1, hux.symm⟩) (Or.inr rfl) hxy (by omega)
          (fun w hw _ hwy => by
            have hw1 : M1 w := hw.elim (fun h => h.1) (fun e => False.elim (hwy e))
            have h1 := hM1_d1 w hw1
            dsimp only [m] at *; omega)
    have hp2 : ∃ p2 : List (V n), G.IsSimplePathIn (fun v => C2 v ∨ S2 v) p2 x y ∧
        3 ≤ p2.length ∧ ∀ s, S2 s → s ∈ p2 :=
      hpath_C2 S2 hS2T x y (Or.inr (Or.inr rfl)) (Or.inl hy2) hxy (by omega)
        (fun w hw _ _ => by
          have hw2 := hall_d2_ge w (hS2T w hw)
          omega)
    have heq := hglue_B S1 S2 x y hS1T hS2T hScov hxy hSinter hp1 hp2
    omega

/-- **Full Connectivity Lifting for `δ(G) ≥ 4`**:
Every cycle-conformal brace `G = (A, B)` with `δ(G) ≥ 4` has NO vertex cut of size `< δ(G)`
(in particular, if `G ≠ K_{n,n}` then `κ(G) = δ(G)`). Uses only Lean core axioms. -/
theorem theorem_nonregular_kappa_ge_minDeg (G : BipGraph n) {δ : Nat}
    (hb : G.IsBrace) (hδ : 4 ≤ δ) (hmin : G.MinDegAtLeast δ) (hconf : G.IsCycleConformal) :
    ∀ T : V n → Prop, G.IsVertexCut T → δ ≤ cardV n T := by
  intro T hTcut
  have hhigh := G.theorem_nonregular_high_connectivity hb hδ hmin hconf
  have hge1 := hhigh.1 T hTcut
  exact Classical.byContradiction fun hlt => by
    have hcard : cardV n T = δ - 1 := by omega
    by_cases hδ4 : δ = 4
    · have h4 := G.brace_four_connected_of_minDeg hb hδ hmin T hTcut
      omega
    · have hκ : G.HasConnectivity (δ - 1) := ⟨hhigh.1, ⟨T, fun _ _ => trivial, hTcut, hcard⟩⟩
      rcases G.exists_atom hκ with ⟨C1, T0, hatom⟩
      have h1side := hhigh.2 T0 hatom.1 hatom.2.1
      rcases h1side with hTB | hTA
      · exact G.theorem_no_onesided_cut_minDeg_sub_one_B hb (by omega) hmin hconf hκ hatom hTB
      · exact G.flip.theorem_no_onesided_cut_minDeg_sub_one_B (G.isBrace_flip hb) (by omega)
          (G.minDegAtLeast_flip hmin) (G.isCycleConformal_flip hconf) (G.hasConnectivity_flip hκ)
          (G.isAtom_flip hatom) (fun a => by simpa [flipV] using hTA a)

end NonRegularFullConnectivity

section DiracIndependentSet
variable {n : Nat}

/-- **Constructive Dirac Cyclability for Independent Sets (`Q ⊆ B`)**:
In any induced subgraph `G[U]` that is connected and has no vertex cut of size `< m` (`m ≥ 2`),
every `m`-element independent subset `Q ⊆ U ∩ B` lies on a common simple cycle in `G[U]`.
Uses only Lean core axioms. -/
theorem dirac_independent_set_B_cycle (G : BipGraph n) {U Q : V n → Prop} {m : Nat}
    (hm : 2 ≤ m)
    (hQU : ∀ x, Q x → U x)
    (hQB : ∀ a, ¬ Q (.inl a))
    (hQcard : cardV n Q = m)
    (hconnU : G.ConnectedIn U)
    (hκU : ∀ S : V n → Prop, G.IsVertexCutIn U S → m ≤ cardV n S) :
    ∃ C : G.SimpleCycle, (∀ x ∈ C.verts, U x) ∧ ∀ x, Q x → x ∈ C.verts := by
  let qs := listOfPred (allV n) Q
  have hqs_nd : qs.Nodup := nodup_listOfPred (nodup_allV n) Q
  have hqs_len : qs.length = m := by dsimp only [qs]; rw [length_listOfPred]; exact hQcard
  have hqs_mem : ∀ x, x ∈ qs ↔ Q x := fun x => by
    dsimp only [qs]; rw [mem_listOfPred]; exact ⟨fun h => h.2, fun h => ⟨mem_allV x, h⟩⟩
  let H := subSGraph G U
  -- Every simple cycle in `H` covering `k` vertices of `B` has length `≥ 2 * k`.
  have hcyc_len_B : ∀ (C : H.SimpleCycle) (k : Nat) (f : Fin k → Fin n),
      (∀ i j : Fin k, f i = f j → i = j) →
      (∀ i : Fin k, encodeV n (.inr (f i)) ∈ C.verts) →
      2 * k ≤ C.verts.length := by
    intro C k f hf_inj hf_mem
    rcases simpleCycle_of_subSGraph G U C with ⟨C_G, _, hC_iff⟩
    let L := C_G.verts.length
    have hL_pos : 0 < L := by have := C_G.len_ge; omega
    have hk_le_B : k ≤ cardFin L (fun idx => isPartB (C_G.verts[idx.1]'idx.2)) := by
      rw [← cardFin_true k]
      have hex_idx : ∀ i : Fin k, ∃ idx : Fin L, C_G.verts[idx.1]'idx.2 = .inr (f i) := fun i => by
        have hm' : (.inr (f i) : V n) ∈ C_G.verts := (hC_iff (.inr (f i))).mpr (hf_mem i)
        rcases List.mem_iff_getElem.mp hm' with ⟨p, hp, hpe⟩
        exact ⟨⟨p, hp⟩, hpe⟩
      let g : Fin k → Fin L := fun i => Classical.choose (hex_idx i)
      have hg_spec : ∀ i, C_G.verts[(g i).1]'(g i).2 = .inr (f i) := fun i => Classical.choose_spec (hex_idx i)
      apply cardFin_le_of_inj g (fun _ => True) (fun idx => isPartB (C_G.verts[idx.1]'idx.2))
      · intro i _; rw [hg_spec i]; trivial
      · intro i _ j _ heq
        have heqV : (.inr (f i) : V n) = .inr (f j) := by
          rw [← hg_spec i, ← hg_spec j, heq]
        exact hf_inj i j (Sum.inr.inj heqV)
    let nxt : Fin L → Fin L := fun i => ⟨(i.1 + 1) % L, Nat.mod_lt _ hL_pos⟩
    have hB_le_A : cardFin L (fun idx => isPartB (C_G.verts[idx.1]'idx.2)) ≤
        cardFin L (fun idx => isPartA (C_G.verts[idx.1]'idx.2)) := by
      apply cardFin_le_of_inj nxt
      · intro i hiB
        have hadj := C_G.edges i
        exact Classical.byContradiction fun hnA =>
          (isPartB_iff_not_isPartA _).mp hiB ((G.adj_flips_partA hadj).mpr hnA)
      · intro i _ j _ hij
        have hval := congrArg Fin.val hij
        dsimp only [nxt] at hval
        by_cases hi : i.1 + 1 < L <;> by_cases hj : j.1 + 1 < L
        · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval; exact Fin.ext (by omega)
        · rw [Nat.mod_eq_of_lt hi, show j.1 + 1 = L by omega, Nat.mod_self] at hval; omega
        · rw [show i.1 + 1 = L by omega, Nat.mod_self, Nat.mod_eq_of_lt hj] at hval; omega
        · exact Fin.ext (by omega)
    have hsp := cardFin_add_compl (fun _ : Fin L => True) (fun idx => isPartA (C_G.verts[idx.1]'idx.2))
    rw [cardFin_true L] at hsp
    have hA_eq : cardFin L (fun idx => True ∧ isPartA (C_G.verts[idx.1]'idx.2)) =
        cardFin L (fun idx => isPartA (C_G.verts[idx.1]'idx.2)) :=
      cardFin_congr (fun _ => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩)
    have hB_eq : cardFin L (fun idx => True ∧ ¬ isPartA (C_G.verts[idx.1]'idx.2)) =
        cardFin L (fun idx => isPartB (C_G.verts[idx.1]'idx.2)) :=
      cardFin_congr (fun idx => ⟨fun h => (isPartB_iff_not_isPartA _).mpr h.2,
        fun h => ⟨trivial, (isPartB_iff_not_isPartA _).mp h⟩⟩)
    have hlen_le : L ≤ C.verts.length := by
      dsimp only [L]
      rw [← listCard_true C_G.verts, ← listCard_true C.verts]
      apply listCard_le_of_inj C_G.nodup (encodeV n)
      · intro v hv _; exact ⟨(hC_iff v).mp hv, trivial⟩
      · intro _ _ _ _ _ _ heq; exact encodeV_inj n heq
    omega
  -- Inductive construction of cycles covering `qs[0..k-1]` for `2 ≤ k ≤ m`.
  have hcover_prefix : ∀ k : Nat, k + 2 ≤ m →
      ∃ C : H.SimpleCycle, ∀ i : Fin qs.length, i.1 < k + 2 → encodeV n (qs[i.1]'i.2) ∈ C.verts := by
    intro k
    induction k with
    | zero =>
      intro _
      let q0 := qs[0]'(by omega)
      let q1 := qs[1]'(by omega)
      have hq01 : q0 ≠ q1 := fun heq => by
        have := nodup_getElem_inj' hqs_nd (by omega) (by omega) heq; omega
      have hq0Q : Q q0 := (hqs_mem q0).mp (List.getElem_mem _)
      have hq1Q : Q q1 := (hqs_mem q1).mp (List.getElem_mem _)
      have hq0U : U q0 := hQU q0 hq0Q
      have hq1U : U q1 := hQU q1 hq1Q
      have hbase : ∃ C0 : H.SimpleCycle, encodeV n q0 ∈ C0.verts ∧ encodeV n q1 ∈ C0.verts := by
        refine H.menger_two_paths_of_nonadj (fun h => hq01 (encodeV_inj n h)) ?_ ?_ ?_
        · rw [subSGraph_adj_encodeV]; rintro ⟨_, _, hadj⟩
          cases hq0 : q0 with
          | inl a => exact hQB a (hq0 ▸ hq0Q)
          | inr b0 => cases hq1 : q1 with
            | inl a => exact hQB a (hq1 ▸ hq1Q)
            | inr b1 => rw [hq0, hq1] at hadj; exact G.adj_inr_inr _ _ hadj
        · have hru := reachIn_lift_subSGraph G U (fun _ => True)
            (G.reachIn_mono (fun v hv => ⟨hv, trivial⟩) (hconnU.2 q0 q1 hq0U hq1U))
          exact H.reachIn_mono (fun _ _ => trivial) hru
        · intro i hi0 hi1
          let v := decodeV n i
          have hiv : i = encodeV n v := (encodeV_decodeV n i).symm
          rw [hiv]
          have hv0 : v ≠ q0 := fun h => hi0 (hiv.trans (congrArg (encodeV n) h))
          have hv1 : v ≠ q1 := fun h => hi1 (hiv.trans (congrArg (encodeV n) h))
          exact Classical.byContradiction fun hnr => by
            let S_G : V n → Prop := fun z => z = v
            have hS_cut : G.IsVertexCutIn U S_G := by
              refine ⟨q0, q1, hq0U, fun h => hv0 h.symm, hq1U, fun h => hv1 h.symm, fun hr => ?_⟩
              have hlift := reachIn_lift_subSGraph G U (fun z => ¬ S_G z) hr
              apply hnr
              apply H.reachIn_mono _ hlift
              intro j hj heq
              rw [← encodeV_decodeV n j] at heq
              exact hj (encodeV_inj n heq)
            have hge := hκU S_G hS_cut
            rw [cardV_singleton] at hge
            omega
      rcases hbase with ⟨C0, hc0, hc1⟩
      refine ⟨C0, fun i hi => ?_⟩
      have h01 : i.1 = 0 ∨ i.1 = 1 := by omega
      rcases h01 with h0 | h1
      · simp only [h0] at *; exact hc0
      · simp only [h1] at *; exact hc1
    | succ k ih =>
      intro hm_le
      rcases ih (by omega) with ⟨C, hC_cov⟩
      let idx := k + 2
      have hidx : idx < qs.length := by dsimp only [idx]; omega
      let w := qs[idx]'hidx
      have hwQ : Q w := (hqs_mem w).mp (List.getElem_mem _)
      have hwU : U w := hQU w hwQ
      by_cases hwC : encodeV n w ∈ C.verts
      · refine ⟨C, fun i hi => ?_⟩
        by_cases hi_lt : i.1 < idx
        · exact hC_cov i hi_lt
        · have hi_eq : i.1 = idx := by omega
          simp only [hi_eq]; exact hwC
      · let Q0 : V n → Prop := fun v => ∃ i : Fin qs.length, i.1 < idx ∧ v = qs[i.1]'i.2
        have hQ0_card : cardV n Q0 = idx := by
          have hle1 : cardV n Q0 ≤ idx := by
            rw [← List.length_finRange (n := idx), ← listCard_true (List.finRange idx)]
            dsimp only [cardV]
            let f : V n → Fin idx := fun v =>
              if hv : Q0 v then ⟨(Classical.choose hv).1, (Classical.choose_spec hv).1⟩
              else ⟨0, by dsimp only [idx]; omega⟩
            apply listCard_le_of_inj (nodup_allV n) f Q0 (fun _ => True)
            · intro _ _ _; exact ⟨List.mem_finRange _, trivial⟩
            · intro u _ hu v _ hv heq
              simp only [f, hu, hv, dite_true] at heq
              have hval := congrArg Fin.val heq
              have hu_sp := Classical.choose_spec hu
              have hv_sp := Classical.choose_spec hv
              rw [hu_sp.2, hv_sp.2]
              have hfin : Classical.choose hu = Classical.choose hv := Fin.ext hval
              rw [hfin]
          have hle2 : idx ≤ cardV n Q0 := by
            rw [← List.length_finRange (n := idx), ← listCard_true (List.finRange idx)]
            dsimp only [cardV]
            let g : Fin idx → V n := fun j => qs[j.1]'(by omega)
            apply listCard_le_of_inj (List.nodup_finRange idx) g (fun _ => True) Q0
            · intro j _ _; exact ⟨mem_allV _, ⟨⟨j.1, by omega⟩, j.2, rfl⟩⟩
            · intro j1 _ _ j2 _ _ heq
              exact Fin.ext (nodup_getElem_inj' hqs_nd (by omega) (by omega) heq)
          omega
        let Q0_enc : Fin (2 * n) → Prop := fun i => ∃ q, Q0 q ∧ i = encodeV n q
        have hQ0_enc_C : ∀ i, Q0_enc i → i ∈ C.verts := by
          rintro i ⟨q, ⟨j, hj, rfl⟩, rfl⟩
          exact hC_cov j hj
        have hQ0_enc_card : cardFin (2 * n) Q0_enc = idx := by
          rw [← hQ0_card, ← cardFin_encodeV n Q0]
          apply cardFin_congr; intro i; constructor
          · rintro ⟨q, hq, rfl⟩; rw [decodeV_encodeV]; exact hq
          · intro hq; exact ⟨decodeV n i, hq, (encodeV_decodeV n i).symm⟩
        have hC_ge_2idx : 2 * idx ≤ C.verts.length := by
          have hex_b : ∀ j : Fin idx, ∃ b : Fin n, qs[j.1]'(by omega) = .inr b := fun j => by
            have hjQ : Q (qs[j.1]'(by omega)) := (hqs_mem _).mp (List.getElem_mem _)
            cases hq : qs[j.1]'(by omega) with
            | inl a => exact False.elim (hQB a (hq ▸ hjQ))
            | inr b => exact ⟨b, rfl⟩
          let f : Fin idx → Fin n := fun j => Classical.choose (hex_b j)
          have hf_eq : ∀ j : Fin idx, qs[j.1]'(by omega) = .inr (f j) := fun j => Classical.choose_spec (hex_b j)
          apply hcyc_len_B C idx f
          · intro j1 j2 heq
            have hq : qs[j1.1]'(by omega) = qs[j2.1]'(by omega) := by
              rw [hf_eq j1, hf_eq j2, heq]
            exact Fin.ext (nodup_getElem_inj' hqs_nd (by omega) (by omega) hq)
          · intro j
            rw [← hf_eq j]
            exact hC_cov ⟨j.1, by omega⟩ j.2
        have hsep : ∀ X : Fin (2 * n) → Prop, ¬ X (encodeV n w) →
            (∀ b, b ∈ C.verts → ¬ X b → ¬ H.ReachIn (fun j => ¬ X j) (encodeV n w) b) →
            idx + 1 ≤ cardFin (2 * n) X := by
          intro X hnXw hX_sep
          exact Classical.byContradiction fun hlt => by
            have hX_le : cardFin (2 * n) X ≤ idx := by omega
            have hex_b : ∃ b, b ∈ C.verts ∧ ¬ X b := Classical.byContradiction fun hnone => by
              have hle : C.verts.length ≤ cardFin (2 * n) X := by
                rw [← listCard_true C.verts]
                apply listCard_le_of_inj C.nodup (fun x => x) (fun _ => True) X
                · intro x hx _; exact ⟨List.mem_finRange _, Classical.byContradiction fun hnX => hnone ⟨x, hx, hnX⟩⟩
                · intro _ _ _ _ _ _ h; exact h
              omega
            rcases hex_b with ⟨b, hbC, hnbX⟩
            let v_b := decodeV n b
            have hb_enc : b = encodeV n v_b := (encodeV_decodeV n b).symm
            rcases simpleCycle_of_subSGraph G U C with ⟨C_G, hC_G_U, hC_G_iff⟩
            have hvb_U : U v_b := hC_G_U v_b ((hC_G_iff v_b).mpr (hb_enc ▸ hbC))
            let S_G : V n → Prop := fun z => U z ∧ X (encodeV n z)
            have hS_le : cardV n S_G ≤ idx := by
              have h1 : cardV n S_G ≤ cardV n (fun z => X (encodeV n z)) :=
                cardV_mono (fun _ h => h.2)
              have h2 : cardV n (fun z => X (encodeV n z)) = cardFin (2 * n) X := by
                rw [← cardFin_encodeV n (fun z => X (encodeV n z))]
                exact cardFin_congr (fun i => by rw [encodeV_decodeV])
              omega
            have hS_cut : G.IsVertexCutIn U S_G := by
              refine ⟨w, v_b, hwU, fun h => hnXw h.2, hvb_U, fun h => hnbX (hb_enc ▸ h.2), fun hr => ?_⟩
              have hr' : G.ReachIn (fun z => U z ∧ ¬ X (encodeV n z)) w v_b :=
                G.reachIn_mono (fun z ⟨hzU, hnzS⟩ => ⟨hzU, fun hX => hnzS ⟨hzU, hX⟩⟩) hr
              have hlift := reachIn_lift_subSGraph G U (fun z => ¬ X (encodeV n z)) hr'
              apply hX_sep b hbC hnbX
              rw [hb_enc]
              apply H.reachIn_mono _ hlift
              intro j hj heq
              rw [← encodeV_decodeV n j] at heq
              exact hj heq
            exact absurd (hκU S_G hS_cut) (by omega)
        rcases H.menger_fan (encodeV n w) (fun i => i ∈ C.verts) hwC (idx + 1) hsep with
          ⟨Ps, hP_spec, hP_disj⟩
        rcases H.fan_reroute_cycle C Q0_enc hQ0_enc_C idx (by dsimp only [idx]; omega) hQ0_enc_card
          (encodeV n w) hwC Ps hP_spec hP_disj with ⟨C1, hwC1, hQ_C1⟩
        refine ⟨C1, fun i hi => ?_⟩
        by_cases hi_lt : i.1 < idx
        · exact hQ_C1 (encodeV n (qs[i.1]'i.2)) ⟨qs[i.1]'i.2, ⟨i, hi_lt, rfl⟩, rfl⟩
        · have hi_eq : i.1 = idx := by omega
          simp only [hi_eq]; exact hwC1
  rcases hcover_prefix (m - 2) (by omega) with ⟨Cf, hCf_cov⟩
  rcases simpleCycle_of_subSGraph G U Cf with ⟨C_G, hC_G_U, hC_G_iff⟩
  refine ⟨C_G, hC_G_U, fun x hxQ => ?_⟩
  rcases List.mem_iff_getElem.mp ((hqs_mem x).mpr hxQ) with ⟨i, hi, rfl⟩
  exact (hC_G_iff _).mpr (hCf_cov ⟨i, hi⟩ (by omega))

end DiracIndependentSet

section NonRegularExtremalResolution
variable {n : Nat}

private theorem finSum_bump_strong : {r : Nat} → (j0 : Fin r) →
    finSum r (fun j => if j = j0 then 2 else 1) = r + 1
  | 0, j0 => Fin.elim0 j0
  | r + 1, j0 => by
    refine Fin.cases (motive := fun x => finSum (r + 1) (fun j => if j = x then 2 else 1) = r + 1 + 1) ?_ ?_ j0
    · rw [finSum_succ]
      have h0 : (if (0 : Fin (r + 1)) = 0 then 2 else 1) = 2 := rfl
      have hrest : finSum r (fun j => if j.succ = (0 : Fin (r + 1)) then 2 else 1) = finSum r (fun _ => 1) :=
        finSum_congr (fun j => by simp [Fin.succ_ne_zero])
      rw [h0, hrest, finSum_const, Nat.mul_one]
      omega
    · intro k
      rw [finSum_succ]
      have h0 : (if (0 : Fin (r + 1)) = k.succ then 2 else 1) = 1 := by
        have hne : (0 : Fin (r + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
        simp [hne]
      have hrest : finSum r (fun j => if j.succ = k.succ then 2 else 1) =
          finSum r (fun j => if j = k then 2 else 1) :=
        finSum_congr (fun j => by
          by_cases hj : j = k
          · subst hj; simp
          · have : j.succ ≠ k.succ := fun h => hj (Fin.succ_inj.mp h)
            simp [hj, this])
      rw [h0, hrest, finSum_bump_strong k]
      omega

private theorem strong_gorsky_kuske_minDeg_ge_four_A (G : BipGraph n) {δ : Nat}
    (hb : G.IsBrace) (hδ : 4 ≤ δ) (hmin : G.MinDegAtLeast δ)
    (a0 : Fin n) (hdeg0 : G.deg (.inl a0) = δ)
    (hconf : G.IsCycleConformal) (hnotK : ¬ G.IsCompleteBipartite) : False := by
  have hn : δ + 1 ≤ n := by
    exact Classical.byContradiction fun hlt => by
      have hle : n ≤ δ := by omega
      exact hnotK (G.isCompleteBipartite_of_minDeg_eq (fun v => Nat.le_trans hle (hmin v)))
  let v : V n := .inl a0
  let U : V n → Prop := fun x => x ≠ v
  let Q : V n → Prop := fun x => G.adj v x
  have hQ_sub : ∀ x, Q x → U x := by
    intro x hx heq
    dsimp only [Q] at hx
    exact G.adj_irrefl v (heq ▸ hx)
  have hQ_B : ∀ a, ¬ Q (.inl a) := fun _ h => h
  have hQ_card : cardV n Q = δ := by simpa [Q, deg] using hdeg0
  let a1 : Fin n := if a0.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have ha10 : a1 ≠ a0 := fun h => by
    have hv := congrArg Fin.val h
    by_cases h0 : a0.1 = 0
    · simp only [a1, h0, ite_true] at hv; omega
    · simp only [a1, h0, ite_false] at hv; omega
  have hQ_cut : G.IsVertexCut Q := by
    refine ⟨v, .inl a1, trivial, fun h => G.adj_irrefl v h, trivial, id, fun hr => ?_⟩
    have hstay : ∀ {x y : V n}, G.ReachIn (fun z => True ∧ ¬ Q z) x y → x = v → y = v := by
      intro x y h' hx
      induction h' with
      | refl _ => exact hx
      | step _ hz hadj ih =>
        exfalso
        exact hz.2 (by change G.adj v _; exact ih ▸ hadj)
    exact ha10 (Sum.inl.inj (hstay hr rfl))
  have hκ_ge : ∀ S : V n → Prop, G.IsVertexCut S → δ ≤ cardV n S :=
    G.theorem_nonregular_kappa_ge_minDeg hb hδ hmin hconf
  have hκG : G.HasConnectivity δ := ⟨hκ_ge, ⟨Q, fun _ _ => trivial, hQ_cut, hQ_card⟩⟩
  have hU_ge : ∀ S : V n → Prop, G.IsVertexCutIn U S → δ - 1 ≤ cardV n S := fun S hcut =>
    G.hasConnectivityIn_del_vertex_ge (by omega) hκG v hcut
  have hconnU : G.ConnectedIn U := by
    let b0 : Fin n := ⟨0, by omega⟩
    refine ⟨⟨.inr b0, Sum.inr_ne_inl⟩, fun x y hx hy => ?_⟩
    exact Classical.byContradiction fun hnr => by
      have hcut0 : G.IsVertexCutIn U (fun _ => False) :=
        ⟨x, y, hx, id, hy, id, fun hr => hnr (G.reachIn_mono (fun _ h => h.1) hr)⟩
      have hge := hU_ge (fun _ => False) hcut0
      rw [cardV_false] at hge
      omega
  have hκU : G.HasConnectivityIn U (δ - 1) := by
    refine ⟨hU_ge, ?_⟩
    exact Classical.byContradiction fun hnone => by
      have hU_ge_delta : ∀ S : V n → Prop, G.IsVertexCutIn U S → δ ≤ cardV n S := by
        intro S hcut
        have hge1 := hU_ge S hcut
        exact Classical.byContradiction fun hlt => by
          have hScard : cardV n S = δ - 1 := by omega
          let S' : V n → Prop := fun z => U z ∧ S z
          have hS'cut : G.IsVertexCutIn U S' := by
            rcases hcut with ⟨x, y, hxU, hnx, hyU, hny, hnr⟩
            refine ⟨x, y, hxU, fun h => hnx h.2, hyU, fun h => hny h.2, fun hr => hnr ?_⟩
            exact G.reachIn_mono (fun z ⟨hzU, hnz'⟩ => ⟨hzU, fun hS => hnz' ⟨hzU, hS⟩⟩) hr
          have hS'le : cardV n S' ≤ cardV n S := cardV_mono (fun _ h => h.2)
          have hS'ge := hU_ge S' hS'cut
          exact hnone ⟨S', fun _ h => h.1, hS'cut, by omega⟩
      rcases G.dirac_independent_set_B_cycle (by omega : 2 ≤ δ) hQ_sub hQ_B hQ_card hconnU hU_ge_delta with
        ⟨C, hCU, hCQ⟩
      exact G.lemma_6_2_neighborhood_non_cyclable hconf v C hCU hCQ
  have hno_cyc : ∃ Q' : V n → Prop, (∀ x, Q' x → U x) ∧ cardV n Q' = (δ - 1) + 1 ∧
      ∀ C : G.SimpleCycle, (∀ x ∈ C.verts, U x) → ¬ ∀ x, Q' x → x ∈ C.verts :=
    ⟨Q, hQ_sub, by omega, fun C hCU => G.lemma_6_2_neighborhood_non_cyclable hconf v C hCU⟩
  rcases watkins_mesner_theorem_1 G U (δ - 1) (by omega) hκU hno_cyc with
    ⟨S, r, cd, hSU, hScard, hr_ge⟩
  have hnSv : ¬ S v := fun h => hSU v h rfl
  let W : V n → Prop := fun x => S x ∨ x = v
  let cdW := G.componentDecomp_of_del_vertex v cd
  have hW_card : cardV n W = δ := by
    have hdisj : ∀ x, ¬ (S x ∧ x = v) := fun x ⟨h1, h2⟩ => hnSv (h2 ▸ h1)
    have hu := cardV_union_disjoint hdisj
    have h1 := cardV_singleton v
    change cardV n W = cardV n S + cardV n (fun x => x = v) at hu
    omega
  have hr_geW : cardV n W ≤ r := by omega
  have hr2 : 2 ≤ r := by omega
  have htouch : ∀ w, W w → ∀ i : Fin r, ∃ u, cdW.CompPiece i u ∧ G.adj w u :=
    G.min_cut_touches_every_component hκG cdW hW_card hr2
  by_cases hWB_ex : ∃ b : Fin n, W (.inr b)
  · rcases hWB_ex with ⟨b0, hb0⟩
    have hwA : 1 ≤ cardFin n (fun a => W (.inl a)) := cardFin_pos_iff.mpr ⟨a0, Or.inr rfl⟩
    have hwB : 1 ≤ cardFin n (fun b => W (.inr b)) := cardFin_pos_iff.mpr ⟨b0, hb0⟩
    let Ds : Fin (cardV n W) → V n → Prop := fun i => cdW.CompPiece ⟨i.1, by omega⟩
    exact G.parity_swap_no_mixed_cut hconf W hwA hwB (by omega) Ds
      (fun i => cdW.piece_connected _)
      (fun i j hij x hi hj => by
        have h := cdW.piece_disjoint hi hj
        have hv : i.1 = j.1 := congrArg (@Fin.val r) h
        exact hij (Fin.ext hv))
      (fun i x hxW hxD => (G.compOf_subset hxD).2 hxW)
      (fun i w hw => htouch w hw _)
      (fun x y hx hadj => by
        rcases cdW.piece_closed ⟨0, by omega⟩ hx trivial hadj with hW | hD
        · exact Or.inr hW
        · exact Or.inl hD)
  · have hWA_only : ∀ b : Fin n, ¬ W (.inr b) := fun b hb => hWB_ex ⟨b, hb⟩
    have hext2 : G.IsMExtendable 2 := G.isBrace_two_extendable_of_n_ge_three hb (by omega)
    have hpartA := G.cut_partition_card_A cdW
    have hpartB := G.cut_partition_card_B cdW
    have hWB0 : cardFin n (fun b => W (.inr b)) = 0 := cardFin_eq_zero_iff.mpr hWA_only
    have hWA_eq : cardFin n (fun a => W (.inl a)) = δ := by
      have := cardV_eq_add W; omega
    dsimp only [W] at hWB0 hWA_eq
    have hsum_pos : 0 < finSum r (fun j => cardFin n (fun a => cdW.CompPiece j (.inl a))) := by
      omega
    rcases finSum_exists_pos hsum_pos with ⟨j0, hj0_pos⟩
    have hstep : ∀ j : Fin r,
        cardFin n (fun a => cdW.CompPiece j (.inl a)) + (if j = j0 then 2 else 1) ≤
          cardFin n (fun b => cdW.CompPiece j (.inr b)) := by
      intro j
      by_cases ha0 : cardFin n (fun a => cdW.CompPiece j (.inl a)) = 0
      · have hj_ne : j ≠ j0 := by intro heq; subst heq; omega
        simp only [ha0, hj_ne, ite_false, Nat.zero_add]
        rcases cdW.piece_nonempty j with ⟨w, hw⟩
        cases w with
        | inl a =>
          have hp : 0 < cardFin n (fun a' => cdW.CompPiece j (.inl a')) := cardFin_pos_iff.mpr ⟨a, hw⟩
          omega
        | inr b => exact cardFin_pos_iff.mpr ⟨b, hw⟩
      · have ha_pos : 1 ≤ cardFin n (fun a => cdW.CompPiece j (.inl a)) := by omega
        have ha_le_sum : cardFin n (fun a => cdW.CompPiece j (.inl a)) ≤
            finSum r (fun i => cardFin n (fun a => cdW.CompPiece i (.inl a))) :=
          finSum_ge_of_elem (fun i => cardFin n (fun a => cdW.CompPiece i (.inl a))) j
        have ha_le : cardFin n (fun a => cdW.CompPiece j (.inl a)) + 2 ≤ n := by omega
        have hexp := G.lemma_6_0_plummer_expansion (m := 2) (by omega) hb.1 (by omega) (by omega) hext2
          (fun a => cdW.CompPiece j (.inl a)) ha_pos ha_le
        have hNB_le : cardFin n (fun b => ∃ a, cdW.CompPiece j (.inl a) ∧ G.adjAB a b) ≤
            cardFin n (fun b => cdW.CompPiece j (.inr b)) := by
          apply cardFin_mono
          rintro b ⟨a, haD, hadj⟩
          rcases cdW.piece_closed j haD trivial ((G.adj_inl_inr a b).mpr hadj) with hW | hD
          · exact False.elim (hWA_only b hW)
          · exact hD
        split <;> omega
    have hsum_le : finSum r (fun j => cardFin n (fun a => cdW.CompPiece j (.inl a)) + (if j = j0 then 2 else 1)) ≤
        finSum r (fun j => cardFin n (fun b => cdW.CompPiece j (.inr b))) :=
      finSum_mono hstep
    rw [finSum_add, finSum_bump_strong j0] at hsum_le
    omega

/-- **Strong Gorsky–Kuske Resolution for `δ(G) ≥ 4`**:
Every cycle-conformal brace (not assumed regular) with minimum degree `δ(G) ≥ 4` is complete
bipartite `K_{n,n}`. Uses ONLY `watkins_mesner_theorem_1`. -/
theorem theorem_strong_gorsky_kuske_minDeg_ge_four (G : BipGraph n) {δ : Nat}
    (hb : G.IsBrace) (hδ : 4 ≤ δ) (hmin : G.MinDegAtLeast δ) (hconf : G.IsCycleConformal) :
    G.IsCompleteBipartite := by
  exact Classical.byContradiction fun hnotK => by
    have hn4 : 4 ≤ n := by
      have hn2 : 2 ≤ n := G.isBrace_n_ge_two hb
      let a0 : Fin n := ⟨0, by omega⟩
      have h1 := hmin (.inl a0)
      have h2 := G.deg_le_n (.inl a0)
      omega
    rcases G.exists_min_deg_vertex (by omega : 0 < n) with ⟨v0, hv0_min⟩
    have hδ0 : 4 ≤ G.deg v0 := Nat.le_trans hδ (hmin v0)
    have hv0_split : (∃ a0, v0 = .inl a0) ∨ (∃ b0, v0 = .inr b0) :=
      match v0 with | .inl a => Or.inl ⟨a, rfl⟩ | .inr b => Or.inr ⟨b, rfl⟩
    rcases hv0_split with ⟨a0, rfl⟩ | ⟨b0, rfl⟩
    · exact G.strong_gorsky_kuske_minDeg_ge_four_A hb hδ0 hv0_min a0 rfl hconf hnotK
    · exact G.flip.strong_gorsky_kuske_minDeg_ge_four_A (G.isBrace_flip hb) hδ0
        (G.minDegAtLeast_flip hv0_min) b0 (G.deg_flip (.inl b0))
        (G.isCycleConformal_flip hconf) (fun hK => hnotK (fun a b => hK b a))

end NonRegularExtremalResolution

section ThreeCutTrivialityAndDeg3Propagation
variable {n : Nat}

/-- **Universal 3-Cut Triviality (`0` external axioms)**:
In every brace `G = (A, B)` with `n ≥ 4`, every `3`-cut `W` partitioning `V(G) \ W` into
nonempty non-adjacent parts `D, R` is strictly one-sided; furthermore, when `W ⊆ A`, there
exists `b0 ∈ B` with `N_G(b0) = W` such that either `D = {b0}` or `R = {b0}`. -/
theorem theorem_brace_three_cut_trivial_A (G : BipGraph n) (hb : G.IsBrace) (hn4 : 4 ≤ n)
    {W D R : V n → Prop}
    (hWcard : cardV n W = 3)
    (hPart : ∀ v, D v ∨ R v ∨ W v)
    (hDR : ∀ v, ¬ (D v ∧ R v))
    (hDW : ∀ v, ¬ (D v ∧ W v))
    (hRW : ∀ v, ¬ (R v ∧ W v))
    (hNoEdge : ∀ u v, D u → R v → ¬ G.adj u v)
    (hDne : ∃ x, D x) (hRne : ∃ y, R y) :
    ((∀ b, ¬ W (.inr b)) ∨ (∀ a, ¬ W (.inl a))) ∧
    (∀ (_hWA : ∀ b, ¬ W (.inr b)), ∃ b0 : Fin n,
      (∀ v, G.adj (.inr b0) v ↔ W v) ∧
      ((∀ v, D v ↔ v = .inr b0) ∨ (∀ v, R v ↔ v = .inr b0))) := by
  have hmin3 := G.brace_minDeg_ge_three hb (by omega)
  have hext2 := G.isBrace_two_extendable_of_n_ge_three hb (by omega)
  let wA := cardFin n (fun a => W (.inl a))
  let wB := cardFin n (fun b => W (.inr b))
  have hw_sum : wA + wB = 3 := by have := cardV_eq_add W; dsimp only [wA, wB]; omega
  have hpartA : cardFin n (fun a => D (.inl a)) +
      cardFin n (fun a => R (.inl a)) + wA = n := by
    have h1 := cardFin_union_disjoint (fun a => hDR (.inl a))
    have h2 := cardFin_union_disjoint (P := fun a => D (.inl a) ∨ R (.inl a)) (Q := fun a => W (.inl a))
      (fun a ⟨h, hW⟩ => h.elim (fun hD => hDW (.inl a) ⟨hD, hW⟩) (fun hR => hRW (.inl a) ⟨hR, hW⟩))
    have hcov : cardFin n (fun a => (D (.inl a) ∨ R (.inl a)) ∨ W (.inl a)) = n :=
      (cardFin_congr (fun a => ⟨fun _ => trivial, fun _ =>
        (hPart (.inl a)).elim (fun h => Or.inl (Or.inl h)) (fun h => h.elim (fun hR => Or.inl (Or.inr hR)) Or.inr)⟩)).trans
        (cardFin_true n)
    dsimp only [wA]; omega
  have hpartB : cardFin n (fun b => D (.inr b)) +
      cardFin n (fun b => R (.inr b)) + wB = n := by
    have h1 := cardFin_union_disjoint (fun b => hDR (.inr b))
    have h2 := cardFin_union_disjoint (P := fun b => D (.inr b) ∨ R (.inr b)) (Q := fun b => W (.inr b))
      (fun b ⟨h, hW⟩ => h.elim (fun hD => hDW (.inr b) ⟨hD, hW⟩) (fun hR => hRW (.inr b) ⟨hR, hW⟩))
    have hcov : cardFin n (fun b => (D (.inr b) ∨ R (.inr b)) ∨ W (.inr b)) = n :=
      (cardFin_congr (fun b => ⟨fun _ => trivial, fun _ =>
        (hPart (.inr b)).elim (fun h => Or.inl (Or.inl h)) (fun h => h.elim (fun hR => Or.inl (Or.inr hR)) Or.inr)⟩)).trans
        (cardFin_true n)
    dsimp only [wB]; omega
  have hpiece_plummer_A : ∀ X XO : V n → Prop,
      (∀ v, X v ∨ XO v ∨ W v) → (∀ v, ¬ (X v ∧ XO v)) → (∀ v, ¬ (X v ∧ W v)) →
      (∀ u v, X u → XO v → ¬ G.adj u v) → (∃ a, X (.inl a)) →
      cardFin n (fun a => X (.inl a)) + 2 ≤ n →
      cardFin n (fun a => X (.inl a)) + 2 ≤ cardFin n (fun b => X (.inr b)) + wB := by
    intro X XO hP hXXO hXW hNE ⟨a0, ha0⟩ hle
    have hapos : 1 ≤ cardFin n (fun a => X (.inl a)) := cardFin_pos_iff.mpr ⟨a0, ha0⟩
    have hexp := G.lemma_6_0_plummer_expansion (m := 2) (by omega) hb.1 (by omega) (by omega) hext2
      (fun a => X (.inl a)) hapos hle
    have hNB : cardFin n (fun b => ∃ a, X (.inl a) ∧ G.adjAB a b) ≤
        cardFin n (fun b => X (.inr b)) + wB := by
      have hsub : cardFin n (fun b => ∃ a, X (.inl a) ∧ G.adjAB a b) ≤
          cardFin n (fun b => X (.inr b) ∨ W (.inr b)) := by
        apply cardFin_mono
        rintro b ⟨a, ha, hadj⟩
        rcases hP (.inr b) with hXb | hOb | hWb
        · exact Or.inl hXb
        · exact False.elim (hNE (.inl a) (.inr b) ha hOb ((G.adj_inl_inr a b).mpr hadj))
        · exact Or.inr hWb
      have hdisj := cardFin_union_disjoint (P := fun b => X (.inr b)) (Q := fun b => W (.inr b))
        (fun b ⟨hX, hW⟩ => hXW (.inr b) ⟨hX, hW⟩)
      dsimp only [wB]; omega
    omega
  have hA_ne_of_wA_le2 : ∀ X XO : V n → Prop,
      wA ≤ 2 → (∀ v, X v ∨ XO v ∨ W v) → (∀ v, ¬ (X v ∧ XO v)) →
      (∀ u v, X u → XO v → ¬ G.adj u v) → (∃ x, X x) → ∃ a, X (.inl a) := by
    intro X XO hwA2 hP _ hNE ⟨x, hx⟩
    cases x with
    | inl a => exact ⟨a, hx⟩
    | inr b =>
      have hdeg : 3 ≤ cardFin n (fun a => G.adjAB a b) := by
        simpa [deg_inr, degB] using hmin3 (.inr b)
      have hex : ∃ a, G.adjAB a b ∧ ¬ W (.inl a) := Classical.byContradiction fun hnone => by
        have hsub : cardFin n (fun a => G.adjAB a b) ≤ wA :=
          cardFin_mono (fun a hadj => Classical.byContradiction fun hn => hnone ⟨a, hadj, hn⟩)
        omega
      rcases hex with ⟨a, hadj, hnW⟩
      rcases hP (.inl a) with hX | hO | hW
      · exact ⟨a, hX⟩
      · exact False.elim (hNE (.inr b) (.inl a) hx hO ((G.adj_inr_inl b a).mpr hadj))
      · exact False.elim (hnW hW)
  have hB_ne_of_wB_le2 : ∀ X XO : V n → Prop,
      wB ≤ 2 → (∀ v, X v ∨ XO v ∨ W v) →
      (∀ u v, X u → XO v → ¬ G.adj u v) → (∃ x, X x) → ∃ b, X (.inr b) := by
    intro X XO hwB2 hP hNE ⟨x, hx⟩
    cases x with
    | inr b => exact ⟨b, hx⟩
    | inl a =>
      have hdeg : 3 ≤ cardFin n (fun b => G.adjAB a b) := by
        simpa [deg_inl, degA] using hmin3 (.inl a)
      have hex : ∃ b, G.adjAB a b ∧ ¬ W (.inr b) := Classical.byContradiction fun hnone => by
        have hsub : cardFin n (fun b => G.adjAB a b) ≤ wB :=
          cardFin_mono (fun b hadj => Classical.byContradiction fun hn => hnone ⟨b, hadj, hn⟩)
        omega
      rcases hex with ⟨b, hadj, hnW⟩
      rcases hP (.inr b) with hX | hO | hW
      · exact ⟨b, hX⟩
      · exact False.elim (hNE (.inl a) (.inr b) hx hO ((G.adj_inl_inr a b).mpr hadj))
      · exact False.elim (hnW hW)
  have h1side : (∀ b, ¬ W (.inr b)) ∨ (∀ a, ¬ W (.inl a)) := by
    by_cases hwA2 : wA ≤ 2
    · by_cases hwB2 : wB ≤ 2
      · have hPart' : ∀ v, R v ∨ D v ∨ W v := fun v =>
          (hPart v).elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim Or.inl (fun h => Or.inr (Or.inr h)))
        have hNE' : ∀ u v, R u → D v → ¬ G.adj u v := fun u v hu hv hadj => hNoEdge v u hv hu (G.adj_symm hadj)
        rcases hA_ne_of_wA_le2 D R hwA2 hPart hDR hNoEdge hDne with ⟨aD, haD⟩
        rcases hA_ne_of_wA_le2 R D hwA2 hPart' (fun v ⟨hR, hD⟩ => hDR v ⟨hD, hR⟩) hNE' hRne with ⟨aR, haR⟩
        rcases hB_ne_of_wB_le2 D R hwB2 hPart hNoEdge hDne with ⟨bD, hbD⟩
        rcases hB_ne_of_wB_le2 R D hwB2 hPart' hNE' hRne with ⟨bR, hbR⟩
        have hD_n : 3 ≤ cardFin n (fun a => D (.inl a)) + wA := by
          have hdeg : 3 ≤ cardFin n (fun a => G.adjAB a bD) := by
            simpa [deg_inr, degB] using hmin3 (.inr bD)
          have hsub : cardFin n (fun a => G.adjAB a bD) ≤ cardFin n (fun a => D (.inl a) ∨ W (.inl a)) := by
            apply cardFin_mono; intro a hadj
            rcases hPart (.inl a) with hD | hR | hW
            · exact Or.inl hD
            · exact False.elim (hNoEdge (.inr bD) (.inl a) hbD hR ((G.adj_inr_inl bD a).mpr hadj))
            · exact Or.inr hW
          have hdisj := cardFin_union_disjoint (P := fun a => D (.inl a)) (Q := fun a => W (.inl a))
            (fun a ⟨hD, hW⟩ => hDW (.inl a) ⟨hD, hW⟩)
          dsimp only [wA]; omega
        have hR_n : 3 ≤ cardFin n (fun a => R (.inl a)) + wA := by
          have hdeg : 3 ≤ cardFin n (fun a => G.adjAB a bR) := by
            simpa [deg_inr, degB] using hmin3 (.inr bR)
          have hsub : cardFin n (fun a => G.adjAB a bR) ≤ cardFin n (fun a => R (.inl a) ∨ W (.inl a)) := by
            apply cardFin_mono; intro a hadj
            rcases hPart (.inl a) with hD | hR | hW
            · exact False.elim (hNE' (.inr bR) (.inl a) hbR hD ((G.adj_inr_inl bR a).mpr hadj))
            · exact Or.inl hR
            · exact Or.inr hW
          have hdisj := cardFin_union_disjoint (P := fun a => R (.inl a)) (Q := fun a => W (.inl a))
            (fun a ⟨hR, hW⟩ => hRW (.inl a) ⟨hR, hW⟩)
          dsimp only [wA]; omega
        have hpD := hpiece_plummer_A D R hPart hDR hDW hNoEdge ⟨aD, haD⟩ (by omega)
        have hpR := hpiece_plummer_A R D hPart' (fun v ⟨hR, hD⟩ => hDR v ⟨hD, hR⟩) hRW hNE' ⟨aR, haR⟩ (by omega)
        omega
      · have hwA0 : wA = 0 := by omega
        exact Or.inr (cardFin_eq_zero_iff.mp hwA0)
    · have hwB0 : wB = 0 := by omega
      exact Or.inl (cardFin_eq_zero_iff.mp hwB0)
  refine ⟨h1side, fun hWA => ?_⟩
  have hwB0 : wB = 0 := cardFin_eq_zero_iff.mpr hWA
  have hwA3 : wA = 3 := by omega
  have hPart' : ∀ v, R v ∨ D v ∨ W v := fun v =>
    (hPart v).elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim Or.inl (fun h => Or.inr (Or.inr h)))
  have hNE' : ∀ u v, R u → D v → ¬ G.adj u v := fun u v hu hv hadj => hNoEdge v u hv hu (G.adj_symm hadj)
  have hnot_both_A : (∀ a, ¬ D (.inl a)) ∨ (∀ a, ¬ R (.inl a)) := by
    exact Classical.byContradiction fun hboth => by
      have hDA_ex : ∃ a, D (.inl a) := Classical.byContradiction fun hn => hboth (Or.inl fun a ha => hn ⟨a, ha⟩)
      have hRA_ex : ∃ a, R (.inl a) := Classical.byContradiction fun hn => hboth (Or.inr fun a ha => hn ⟨a, ha⟩)
      rcases hDA_ex with ⟨aD, haD⟩
      rcases hRA_ex with ⟨aR, haR⟩
      have hDA_pos : 1 ≤ cardFin n (fun a => D (.inl a)) := cardFin_pos_iff.mpr ⟨aD, haD⟩
      have hRA_pos : 1 ≤ cardFin n (fun a => R (.inl a)) := cardFin_pos_iff.mpr ⟨aR, haR⟩
      have hpD := hpiece_plummer_A D R hPart hDR hDW hNoEdge ⟨aD, haD⟩ (by omega)
      have hpR := hpiece_plummer_A R D hPart' (fun v ⟨hR, hD⟩ => hDR v ⟨hD, hR⟩) hRW hNE' ⟨aR, haR⟩ (by omega)
      omega
  have hsing_of_noA : ∀ X XO : V n → Prop,
      (∀ v, X v ∨ XO v ∨ W v) → (∀ v, ¬ (X v ∧ W v)) →
      (∀ u v, X u → XO v → ¬ G.adj u v) → (∃ x, X x) → (∀ a, ¬ X (.inl a)) →
      ∃ b0 : Fin n, (∀ v, G.adj (.inr b0) v ↔ W v) ∧ ∀ v, X v ↔ v = .inr b0 := by
    intro X XO hP hXW hNE ⟨x0, hx0⟩ hnoA
    have hb0_ex : ∃ b0 : Fin n, X (.inr b0) := by
      cases x0 with
      | inl a => exact False.elim (hnoA a hx0)
      | inr b => exact ⟨b, hx0⟩
    rcases hb0_ex with ⟨b0, hb0⟩
    have hX_single : ∀ b : Fin n, X (.inr b) → b = b0 := by
      intro b hbX
      exact Classical.byContradiction fun hne => by
        let S2 : Fin n → Prop := fun y => y = b0 ∨ y = b
        have hS2_card : cardFin n S2 = 2 := by
          have hu := cardFin_union_disjoint (P := fun y => y = b0) (Q := fun y => y = b)
            (fun _ ⟨e1, e2⟩ => hne (e2.symm.trans e1))
          rw [cardFin_singleton, cardFin_singleton] at hu; exact hu
        have hexp := G.lemma_6_0_plummer_expansion_B (m := 2) (by omega) hb.1 (by omega) (by omega) hext2
          S2 (by omega) (by omega)
        have hsub : cardFin n (fun a => ∃ y, S2 y ∧ G.adjAB a y) ≤ wA := by
          apply cardFin_mono
          rintro a ⟨y, e | e, hadj⟩
          · rcases hP (.inl a) with hXa | hOa | hWa
            · exact False.elim (hnoA a hXa)
            · exact False.elim (hNE (.inr b0) (.inl a) hb0 hOa ((G.adj_inr_inl b0 a).mpr (e ▸ hadj)))
            · exact hWa
          · rcases hP (.inl a) with hXa | hOa | hWa
            · exact False.elim (hnoA a hXa)
            · exact False.elim (hNE (.inr b) (.inl a) hbX hOa ((G.adj_inr_inl b a).mpr (e ▸ hadj)))
            · exact hWa
        omega
    have hadj_W : ∀ v, G.adj (.inr b0) v ↔ W v := by
      have hsub : ∀ v, G.adj (.inr b0) v → W v := by
        intro v hadj
        cases v with
        | inr b' => exact False.elim hadj
        | inl a =>
          rcases hP (.inl a) with hXa | hOa | hWa
          · exact False.elim (hnoA a hXa)
          · exact False.elim (hNE (.inr b0) (.inl a) hb0 hOa hadj)
          · exact hWa
      refine fun v => ⟨hsub v, fun hvW => Classical.byContradiction fun hn => ?_⟩
      have hlt : G.deg (.inr b0) < cardV n W := by
        rw [deg]
        exact cardV_strict_mono hsub ⟨v, hn, hvW⟩
      have hge := hmin3 (.inr b0)
      omega
    refine ⟨b0, hadj_W, fun v => ?_⟩
    cases v with
    | inl a => exact ⟨fun h => False.elim (hnoA a h), fun h => False.elim (Sum.inl_ne_inr h)⟩
    | inr b => exact ⟨fun h => congrArg Sum.inr (hX_single b h), fun h => (Sum.inr.inj h) ▸ hb0⟩
  rcases hnot_both_A with hDA0 | hRA0
  · rcases hsing_of_noA D R hPart hDW hNoEdge hDne hDA0 with ⟨b0, hadj, huniq⟩
    exact ⟨b0, hadj, Or.inl huniq⟩
  · rcases hsing_of_noA R D hPart' hRW hNE' hRne hRA0 with ⟨b0, hadj, huniq⟩
    exact ⟨b0, hadj, Or.inr huniq⟩

/-- **Corollary (No Two Non-Singleton Sides Around Any `3`-Cut)**:
In any brace `G` with `n ≥ 4`, if `W` is a `3`-cut partitioning `V(G) \ W` into `D` and `R`
with no edges between `D` and `R`, then `|D| ≥ 2` and `|R| ≥ 2` cannot simultaneously hold. -/
theorem theorem_brace_three_cut_no_two_nonsingleton (G : BipGraph n) (hb : G.IsBrace) (hn4 : 4 ≤ n)
    {W D R : V n → Prop}
    (hWcard : cardV n W = 3)
    (hPart : ∀ v, D v ∨ R v ∨ W v)
    (hDR : ∀ v, ¬ (D v ∧ R v))
    (hDW : ∀ v, ¬ (D v ∧ W v))
    (hRW : ∀ v, ¬ (R v ∧ W v))
    (hNoEdge : ∀ u v, D u → R v → ¬ G.adj u v)
    (hD2 : 2 ≤ cardV n D) (hR2 : 2 ≤ cardV n R) : False := by
  have hDne : ∃ x, D x := cardV_pos_iff.mp (by omega)
  have hRne : ∃ y, R y := cardV_pos_iff.mp (by omega)
  have htriv := G.theorem_brace_three_cut_trivial_A hb hn4 hWcard hPart hDR hDW hRW hNoEdge hDne hRne
  have hsing_contra : ∀ (X : V n → Prop) (v0 : V n), 2 ≤ cardV n X → (∀ v, X v ↔ v = v0) → False := by
    intro X v0 h2 hiff
    have hc : cardV n X = 1 := (cardV_congr hiff).trans (cardV_singleton v0)
    omega
  rcases htriv.1 with hWA | hWB
  · rcases htriv.2 hWA with ⟨b0, _, hD | hR⟩
    · exact hsing_contra D (.inr b0) hD2 hD
    · exact hsing_contra R (.inr b0) hR2 hR
  · have htrivF := G.flip.theorem_brace_three_cut_trivial_A (G.isBrace_flip hb) hn4
      (by simpa [cardV_flip] using hWcard)
      (fun v => hPart (flipV v))
      (fun v => hDR (flipV v))
      (fun v => hDW (flipV v))
      (fun v => hRW (flipV v))
      (fun u v hu hv hadj => hNoEdge (flipV u) (flipV v) hu hv ((G.adj_flip_iff u v).mp hadj))
      (by rcases hDne with ⟨x, hx⟩; exact ⟨flipV x, by simpa using hx⟩)
      (by rcases hRne with ⟨y, hy⟩; exact ⟨flipV y, by simpa using hy⟩)
    have hWA' : ∀ b, ¬ W (flipV (.inr b)) := fun b => by simpa [flipV] using hWB b
    rcases htrivF.2 hWA' with ⟨a0, _, hD | hR⟩
    · exact hsing_contra (fun v => D (flipV v)) (.inr a0) (by rw [cardV_flip]; exact hD2) hD
    · exact hsing_contra (fun v => R (flipV v)) (.inr a0) (by rw [cardV_flip]; exact hR2) hR

/-- Any triple failing cyclability after one vertex is deleted consists entirely of its
degree-three neighbors. The deleted vertex can have arbitrary degree. -/
theorem noncyclable_triple_terminals (G : BipGraph n) (hb : G.IsBrace) (hn4 : 4 ≤ n)
    (v : V n) (Q : V n → Prop) (hQU : ∀ z, Q z → z ≠ v) (hQcard : cardV n Q = 3)
    (hno : ∀ C : G.SimpleCycle, (∀ z ∈ C.verts, z ≠ v) → ¬ ∀ z, Q z → z ∈ C.verts) :
    ∀ z, Q z → G.adj v z ∧ G.deg z = 3 := by
  intro b3 hb3Q
  have hrest_card : cardV n (fun z => Q z ∧ z ≠ b3) = 2 := by
    have hsp := cardV_add_compl Q (fun z => z = b3)
    have h1 : cardV n (fun z => Q z ∧ z = b3) = 1 := by
      rw [← cardV_singleton b3]
      exact cardV_congr (fun z => ⟨fun h => h.2, fun e => ⟨e ▸ hb3Q, e⟩⟩)
    change cardV n (fun z => Q z ∧ z = b3) + cardV n (fun z => Q z ∧ z ≠ b3) = cardV n Q at hsp
    rw [h1, hQcard] at hsp
    omega
  rcases two_distinct_of_card_ge_two (by omega : 2 ≤ cardV n (fun z => Q z ∧ z ≠ b3)) with
    ⟨b1, b2, ⟨hb1Q, hb13⟩, ⟨hb2Q, hb23⟩, hb12⟩
  have hQ_iff : ∀ z, Q z ↔ z = b1 ∨ z = b2 ∨ z = b3 := by
    have hsub (z : V n) (hz : z = b1 ∨ z = b2 ∨ z = b3) : Q z := by
      rcases hz with rfl | rfl | rfl <;> assumption
    have hcard := cardV_three_distinct hb12 hb13 hb23
    intro z; refine ⟨fun hz => Classical.byContradiction fun hn => ?_, hsub z⟩
    have hlt := cardV_strict_mono hsub ⟨z, hn, hz⟩
    omega
  let U : V n → Prop := fun z => z ≠ v
  let Hs := subSGraph G U
  have hU_ge2 : ∀ S : V n → Prop, G.IsVertexCutIn U S → 2 ≤ cardV n S := by
    intro S hcut
    let S' : V n → Prop := fun z => S z ∨ z = v
    have hS'cut : G.IsVertexCut S' := by
      rcases hcut with ⟨x, y, hxv, hnx, hyv, hny, hnr⟩
      refine ⟨x, y, trivial, fun h => h.elim hnx hxv, trivial, fun h => h.elim hny hyv, fun hr => hnr ?_⟩
      exact G.reachIn_mono (fun z ⟨_, hns'⟩ => ⟨fun e => hns' (Or.inr e), fun hs => hns' (Or.inl hs)⟩) hr
    have h3 := G.brace_three_connected hb (by omega) S' hS'cut
    have hle : cardV n S' ≤ cardV n S + 1 := by
      have hu := cardV_union_add_inter S (fun z => z = v)
      rw [cardV_singleton] at hu
      dsimp only [S']; omega
    omega
  rcases G.induced_pair_cycle (U := U) (a := b1) (b := b2) (c := b3)
      (hQU _ hb1Q) (hQU _ hb2Q) (hQU _ hb3Q) hb12 hb13 hb23 hU_ge2 with
    ⟨C0, hb1C0, hb2C0⟩
  have hnb3C0 : encodeV n b3 ∉ C0.verts := by
    intro hm
    rcases simpleCycle_of_subSGraph G U C0 with ⟨C_G, hCU, hC_iff⟩
    apply hno C_G hCU
    intro z hzQ
    rcases (hQ_iff z).mp hzQ with rfl | rfl | rfl
    · exact (hC_iff _).mpr hb1C0
    · exact (hC_iff _).mpr hb2C0
    · exact (hC_iff _).mpr hm
  have hex_X : ∃ X : Fin (2 * n) → Prop,
      ¬ X (encodeV n b3) ∧ cardFin (2 * n) X ≤ 2 ∧
      ∀ c, c ∈ C0.verts → ¬ X c → ¬ Hs.ReachIn (fun i => ¬ X i) (encodeV n b3) c := by
    exact Classical.byContradiction fun hnone => by
      have hsep3 : ∀ X : Fin (2 * n) → Prop, ¬ X (encodeV n b3) →
          (∀ c, c ∈ C0.verts → ¬ X c → ¬ Hs.ReachIn (fun i => ¬ X i) (encodeV n b3) c) →
          3 ≤ cardFin (2 * n) X := by
        intro X hnX hsep
        exact Classical.byContradiction fun hlt => by exact hnone ⟨X, hnX, by omega, hsep⟩
      rcases Hs.menger_fan (encodeV n b3) (fun i => i ∈ C0.verts) hnb3C0 3 hsep3 with
        ⟨Ps, hP_spec, hP_disj⟩
      let Q0 : Fin (2 * n) → Prop := fun i => i = encodeV n b1 ∨ i = encodeV n b2
      have hQ0_C0 : ∀ q, Q0 q → q ∈ C0.verts := by
        rintro q (rfl | rfl); exact hb1C0; exact hb2C0
      have hQ0_card : cardFin (2 * n) Q0 = 2 := by
        have hdisj : ∀ i, ¬ (i = encodeV n b1 ∧ i = encodeV n b2) := fun _ ⟨e1, e2⟩ =>
          hb12 (encodeV_inj n (e1.symm.trans e2))
        have hu := cardFin_union_disjoint hdisj
        rw [cardFin_singleton, cardFin_singleton] at hu; exact hu
      rcases Hs.fan_reroute_cycle C0 Q0 hQ0_C0 2 (by omega) hQ0_card (encodeV n b3) hnb3C0 Ps hP_spec hP_disj with
        ⟨C1, hb3C1, hQ0_C1⟩
      rcases simpleCycle_of_subSGraph G U C1 with ⟨C_G, hCU, hC_iff⟩
      apply hno C_G hCU
      intro z hzQ
      rcases (hQ_iff z).mp hzQ with rfl | rfl | rfl
      · exact (hC_iff _).mpr (hQ0_C1 _ (Or.inl rfl))
      · exact (hC_iff _).mpr (hQ0_C1 _ (Or.inr rfl))
      · exact (hC_iff _).mpr hb3C1
  rcases hex_X with ⟨X, hnX3, hX_le2, hX_sep⟩
  let S : V n → Prop := fun z => U z ∧ X (encodeV n z)
  have hS_le2 : cardV n S ≤ 2 := by
    have h1 : cardV n S ≤ cardV n (fun z => X (encodeV n z)) := cardV_mono (fun _ h => h.2)
    have h2 : cardV n (fun z => X (encodeV n z)) = cardFin (2 * n) X := by
      rw [← cardFin_encodeV n (fun z => X (encodeV n z))]
      exact cardFin_congr (fun i => by rw [encodeV_decodeV])
    omega
  have hnot_bi : ∀ bi bj : V n, (bi = b1 ∧ bj = b2) ∨ (bi = b2 ∧ bj = b1) →
      encodeV n bi ∈ C0.verts → encodeV n bj ∈ C0.verts →
      ¬ X (encodeV n bi) := by
    intro bi bj hpair hbiC0 hbjC0 hXbi
    have hbij : bi ≠ bj := hpair.elim (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ hb12) (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ hb12.symm)
    have hsep2 := G.induced_cycle_fan_bound hU_ge2 (hQU _ hb3Q) C0
      (by have := C0.len_ge; omega)
    rcases Hs.menger_fan (encodeV n b3) (fun i => i ∈ C0.verts) hnb3C0 2 hsep2 with
      ⟨Ps, hP_spec, hP_disj⟩
    have hhit_tail : ∀ t : Fin 2, ∃ z ∈ (Ps t).tail, X z := by
      intro t
      rcases hP_spec t with ⟨bt, hne, _, hfst, hlst, hbtC0, hch, _⟩
      exact Classical.byContradiction fun hnone => by
        have hall_nX : ∀ z ∈ Ps t, ¬ X z := by
          cases hp : Ps t with
          | nil => exact False.elim (hne hp)
          | cons hd tl =>
            have hhd : hd = encodeV n b3 := by rw [hp] at hfst; exact Option.some.inj hfst
            intro z hz
            rw [List.mem_cons] at hz
            rcases hz with rfl | htl
            · exact hhd ▸ hnX3
            · exact fun hXz => hnone ⟨z, hp ▸ htl, hXz⟩
        have hnbtX : ¬ X bt := hall_nX bt (mem_of_lastOpt_eq hlst)
        exact hX_sep bt hbtC0 hnbtX (Hs.reachIn_of_adjChain (Ps t) (fun z => ¬ X z) hch hall_nX hfst hlst)
    rcases hhit_tail 0 with ⟨z0, hz0_tl, hXz0⟩
    rcases hhit_tail 1 with ⟨z1, hz1_tl, hXz1⟩
    have h01 : (0 : Fin 2) ≠ 1 := fun h => by have := congrArg Fin.val h; omega
    have hz01 : z0 ≠ z1 := fun e => hP_disj 0 1 h01 z0 hz0_tl (e ▸ hz1_tl)
    have hX_pair : encodeV n bi = z0 ∨ encodeV n bi = z1 :=
      Classical.byContradiction fun hnot => by
        let X2 : Fin (2 * n) → Prop := fun q => q = z0 ∨ q = z1
        have hX2_card : cardFin (2 * n) X2 = 2 := by
          have hu := cardFin_union_disjoint (P := fun q => q = z0) (Q := fun q => q = z1)
            (fun _ ⟨e1, e2⟩ => hz01 (e1.symm.trans e2))
          rw [cardFin_singleton, cardFin_singleton] at hu; exact hu
        have hlt := cardFin_strict_mono (n := 2 * n) (P := X2) (Q := X)
          (by rintro q (rfl | rfl) <;> assumption) ⟨encodeV n bi, hnot, hXbi⟩
        omega
    have hbi_end : ∃ t : Fin 2, GorskyKuske.lastOpt (Ps t) = some (encodeV n bi) := by
      have ht_mem : ∃ t : Fin 2, encodeV n bi ∈ Ps t := by
        rcases hX_pair with e | e
        · exact ⟨0, List.mem_of_mem_tail (e ▸ hz0_tl)⟩
        · exact ⟨1, List.mem_of_mem_tail (e ▸ hz1_tl)⟩
      rcases ht_mem with ⟨t, ht⟩
      rcases hP_spec t with ⟨bt, _, _, _, hlst, _, _, huniq⟩
      have hbeq : encodeV n bi = bt := huniq _ ht hbiC0
      exact ⟨t, hbeq ▸ hlst⟩
    let Q0' : Fin (2 * n) → Prop := fun i => i = encodeV n bj
    have hQ0'_C0 : ∀ q, Q0' q → q ∈ C0.verts := fun q hq => hq ▸ hbjC0
    have hQ0'_card : cardFin (2 * n) Q0' = 1 := cardFin_singleton _
    rcases Hs.fan_reroute_cycle_full C0 Q0' hQ0'_C0 1 (by omega) hQ0'_card (encodeV n b3) hnb3C0
      Ps hP_spec hP_disj with ⟨C1, hb3C1, hQ0'_C1, i, j, hij, hi_cov, hj_cov⟩
    rcases hbi_end with ⟨t, ht_lst⟩
    have hbi_C1 : encodeV n bi ∈ C1.verts := by
      have hcov_all : i = t ∨ j = t := by
        have h1 : i.1 = 0 ∨ i.1 = 1 := by omega
        have h2 : j.1 = 0 ∨ j.1 = 1 := by omega
        have h3 : t.1 = 0 ∨ t.1 = 1 := by omega
        by_cases hit : i = t
        · exact Or.inl hit
        · have hne1 : i.1 ≠ t.1 := fun e => hit (Fin.ext e)
          exact Or.inr (Fin.ext (by have hne2 : i.1 ≠ j.1 := fun e => hij (Fin.ext e); omega))
      rcases hcov_all with rfl | rfl
      · exact hi_cov _ ht_lst
      · exact hj_cov _ ht_lst
    rcases simpleCycle_of_subSGraph G U C1 with ⟨C_G, hCU, hC_iff⟩
    apply hno C_G hCU
    intro z hzQ
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases (hQ_iff z).mp hzQ with rfl | rfl | rfl
      · exact (hC_iff _).mpr hbi_C1
      · exact (hC_iff _).mpr (hQ0'_C1 _ rfl)
      · exact (hC_iff _).mpr hb3C1
    · rcases (hQ_iff z).mp hzQ with rfl | rfl | rfl
      · exact (hC_iff _).mpr (hQ0'_C1 _ rfl)
      · exact (hC_iff _).mpr hbi_C1
      · exact (hC_iff _).mpr hb3C1
  have hnX1 : ¬ X (encodeV n b1) := hnot_bi b1 b2 (Or.inl ⟨rfl, rfl⟩) hb1C0 hb2C0
  have hnX2 : ¬ X (encodeV n b2) := hnot_bi b2 b1 (Or.inr ⟨rfl, rfl⟩) hb2C0 hb1C0
  have hnS1 : ¬ S b1 := fun h => hnX1 h.2
  have hnS2 : ¬ S b2 := fun h => hnX2 h.2
  have hnS3 : ¬ S b3 := fun h => hnX3 h.2
  have hS_cut : G.IsVertexCutIn U S := by
    refine ⟨b3, b1, hQU _ hb3Q, hnS3, hQU _ hb1Q, hnS1, fun hr => ?_⟩
    have hr' : G.ReachIn (fun z => U z ∧ ¬ X (encodeV n z)) b3 b1 :=
      G.reachIn_mono (fun z ⟨hzU, hnz⟩ => ⟨hzU, fun hX => hnz ⟨hzU, hX⟩⟩) hr
    have hlift := reachIn_lift_subSGraph G U (fun z => ¬ X (encodeV n z)) hr'
    apply hX_sep (encodeV n b1) hb1C0 hnX1
    apply Hs.reachIn_mono _ hlift
    intro k hk heq
    rw [← encodeV_decodeV n k] at heq
    exact hk heq
  have hS_ge2 := hU_ge2 S hS_cut
  have hS_eq2 : cardV n S = 2 := by omega
  let W : V n → Prop := fun z => S z ∨ z = v
  have hnSv : ¬ S v := fun h => h.1 rfl
  have hW_card : cardV n W = 3 := by
    have hdisj : ∀ z, ¬ (S z ∧ z = v) := fun _ ⟨h1, h2⟩ => hnSv (h2 ▸ h1)
    have hu := cardV_union_disjoint hdisj
    rw [cardV_singleton] at hu
    dsimp only [W]; omega
  let D : V n → Prop := G.CompOf (fun _ => True) W b3
  let R : V n → Prop := fun z => ¬ W z ∧ ¬ D z
  have hnW3 : ¬ W b3 := by rintro (h | h); exact hnS3 h; exact hQU _ hb3Q h
  have hnW1 : ¬ W b1 := by rintro (h | h); exact hnS1 h; exact hQU _ hb1Q h
  have hnW2 : ¬ W b2 := by rintro (h | h); exact hnS2 h; exact hQU _ hb2Q h
  have outside (t : V n) (htC : encodeV n t ∈ C0.verts) (htX : ¬ X (encodeV n t)) : ¬ D t := by
    intro hreach
    have hr' : G.ReachIn (fun z => U z ∧ ¬ X (encodeV n z)) b3 t := by
      apply G.reachIn_mono _ hreach
      rintro z ⟨_, hnzW⟩
      refine ⟨fun heq => hnzW (Or.inr heq), fun hX => hnzW (Or.inl ⟨fun heq => hnzW (Or.inr heq), hX⟩)⟩
    have hlift := reachIn_lift_subSGraph G U (fun z => ¬ X (encodeV n z)) hr'
    apply hX_sep (encodeV n t) htC htX
    apply Hs.reachIn_mono _ hlift
    intro k hk heq
    rw [← encodeV_decodeV n k] at heq
    exact hk heq
  have hPart : ∀ z, D z ∨ R z ∨ W z := fun z => by
    by_cases hW : W z; exact Or.inr (Or.inr hW)
    by_cases hD : D z; exact Or.inl hD
    exact Or.inr (Or.inl ⟨hW, hD⟩)
  have hDR : ∀ z, ¬ (D z ∧ R z) := fun _ ⟨hD, _, hnD⟩ => hnD hD
  have hDW : ∀ z, ¬ (D z ∧ W z) := fun _ ⟨hD, hW⟩ => (G.compOf_subset hD).2 hW
  have hRW : ∀ z, ¬ (R z ∧ W z) := fun _ ⟨⟨hnW, _⟩, hW⟩ => hnW hW
  have hNoEdge : ∀ x y, D x → R y → ¬ G.adj x y := fun x y hx hy hadj =>
    hy.2 (G.compOf_closed hx trivial hy.1 hadj)
  have hxD : D b3 := G.compOf_mem_self trivial hnW3
  have h1R : R b1 := ⟨hnW1, outside b1 hb1C0 hnX1⟩
  have h2R : R b2 := ⟨hnW2, outside b2 hb2C0 hnX2⟩
  have two {P : V n → Prop} {a b : V n} (ha : P a) (hb' : P b) (hab : a ≠ b) :
      2 ≤ cardV n P := by
    have hc := cardV_union_disjoint (P := fun z => z = a) (Q := fun z => z = b)
      (fun _ ⟨e₁, e₂⟩ => hab (e₁.symm.trans e₂))
    rw [cardV_singleton, cardV_singleton] at hc
    have hle := cardV_mono (P := fun z => z = a ∨ z = b) (Q := P)
      (fun _ h => h.elim (fun e => e ▸ ha) (fun e => e ▸ hb'))
    omega
  have hD_single (t : V n) (ht : D t) : t = b3 :=
    Classical.byContradiction fun hne =>
      G.theorem_brace_three_cut_no_two_nonsingleton hb hn4 hW_card hPart hDR hDW hRW
        hNoEdge (two ht hxD hne) (two h1R h2R hb12)
  have hsub (t : V n) (ht : G.adj b3 t) : W t := by
    apply Classical.byContradiction; intro hnW
    have he := hD_single t (G.compOf_closed hxD trivial hnW ht)
    exact G.adj_irrefl b3 (he ▸ ht)
  have hmin : 3 ≤ cardV n (G.adj b3) := G.brace_minDeg_ge_three hb (by omega) b3
  have hdeg : G.deg b3 = 3 := Nat.le_antisymm (Nat.le_trans (cardV_mono hsub) (Nat.le_of_eq hW_card)) hmin
  refine ⟨G.adj_symm ?_, hdeg⟩
  apply Classical.byContradiction; intro hn
  have hlt := cardV_strict_mono hsub ⟨v, hn, Or.inr rfl⟩
  rw [hW_card] at hlt
  exact (Nat.not_lt_of_ge hmin) hlt

/-- At a degree-three root, its neighborhood is the only possible failing triple. -/
theorem degree_three_noncyclable_triple_eq_neighbors (G : BipGraph n) (hb : G.IsBrace) (hn4 : 4 ≤ n)
    (v : V n) (hv : G.deg v = 3) (Q : V n → Prop)
    (hQU : ∀ z, Q z → z ≠ v) (hQcard : cardV n Q = 3)
    (hno : ∀ C : G.SimpleCycle, (∀ z ∈ C.verts, z ≠ v) → ¬ ∀ z, Q z → z ∈ C.verts) :
    ∀ z, Q z ↔ G.adj v z := by
  have hsub (z) (hz : Q z) : G.adj v z :=
    (G.noncyclable_triple_terminals hb hn4 v Q hQU hQcard hno z hz).1
  intro z
  refine ⟨hsub z, fun hz => Classical.byContradiction fun hn => ?_⟩
  have hlt := cardV_strict_mono hsub ⟨z, hn, hz⟩
  change cardV n Q < G.deg v at hlt
  rw [hQcard, hv] at hlt
  exact (Nat.lt_irrefl 3) hlt

/-- **Degree-3 Propagation Theorem**:
In every cycle-conformal brace `G` (`n ≥ 3`) having at least one vertex of degree `3`,
ALL vertices of `G` have degree `3` (i.e., `G` is cubic). Uses only Lean core axioms. -/
theorem theorem_deg3_implies_cubic (G : BipGraph n) (hb : G.IsBrace) (hn3 : 3 ≤ n)
    (hconf : G.IsCycleConformal) (h3 : ∃ v0 : V n, G.deg v0 = 3) :
    G.IsRegular 3 := by
  by_cases hn4 : 4 ≤ n
  · have hadj_prop (u w : V n) (hadj : G.adj u w) (hdu : G.deg u = 3) : G.deg w = 3 :=
      (G.noncyclable_triple_terminals hb hn4 u (G.adj u)
        (fun _ hz e => G.adj_irrefl _ (e ▸ hz)) hdu
        (G.lemma_6_2_neighborhood_non_cyclable hconf u) w hadj).2
    rcases h3 with ⟨v0, hv0⟩
    intro v
    have hr := hb.1.2 v0 v trivial trivial
    induction hr with
    | refl _ => exact hv0
    | step _ _ hadj ih => exact hadj_prop _ _ hadj ih
  · have hn_eq3 : n = 3 := by omega
    have hmin3 := G.brace_minDeg_ge_three hb hn3
    intro v
    have hlo := hmin3 v
    have hhi := G.deg_le_n v
    omega

/-- **Strong Gorsky–Kuske Dichotomy (Using ONLY `watkins_mesner_theorem_1`)**:
Every cycle-conformal brace `G` is EITHER complete bipartite `K_{n,n}`, OR `3`-regular (cubic).
Combined with Gorsky & Kuske (`arXiv:2602.07331`, Theorem 1.3), this already settles Strong
Conjecture 1.5 across all cycle-conformal braces with only a single classical axiom. -/
theorem theorem_strong_gorsky_kuske_dichotomy (G : BipGraph n)
    (hb : G.IsBrace) (hconf : G.IsCycleConformal) :
    G.IsCompleteBipartite ∨ G.IsRegular 3 := by
  rcases hb.2 with ⟨_, hK⟩ | ⟨hn3, _⟩
  · exact Or.inl hK
  · by_cases h4 : G.MinDegAtLeast 4
    · exact Or.inl (G.theorem_strong_gorsky_kuske_minDeg_ge_four hb (Nat.le_refl 4) h4 hconf)
    · have hex3 : ∃ v : V n, G.deg v = 3 := by
        have hmin3 := G.brace_minDeg_ge_three hb hn3
        exact Classical.byContradiction fun hno =>
          h4 (fun v => Classical.byContradiction fun hlt => by
            have h3 := hmin3 v
            exact hno ⟨v, by omega⟩)
      exact Or.inr (G.theorem_deg3_implies_cubic hb hn3 hconf hex3)

end ThreeCutTrivialityAndDeg3Propagation

end BipGraph

/-- **Classical External Axiom — Watkins–Mesner (1967, Theorem 2)**:
In any finite simple graph `H = G[U]` with vertex connectivity `λ = 2`, if some `3`-element
subset `Q ⊆ U` lies on no simple cycle of `H`, then there exists `S ⊆ U` satisfying one of
Types I, II, or III (M. E. Watkins & D. M. Mesner, *Canad. J. Math.* 19, 1967, 1319–1328,
Theorem 2):
- **Type I**: `|S| = 2` separating `H - S` into `r ≥ 3` components;
- **Type II**: `S = {s, s1, s2, s3}` of 4 distinct vertices with each `{s, s_m}` separating `H`;
- **Type III**: `S = {s11, s21, s12, s22, s13, s23}` of 6 distinct vertices with each
  `{s1m, s2m}` separating `H`, and no `s1m`--`s2p` arc with interior outside `S` for `m ≠ p`. -/
axiom watkins_mesner_theorem_2 {n : Nat} (G : BipGraph n) (U : V n → Prop) :
  G.HasConnectivityIn U 2 →
  (∃ Q : V n → Prop, (∀ x, Q x → U x) ∧ cardV n Q = 3 ∧
    ∀ C : G.SimpleCycle, (∀ x ∈ C.verts, U x) → ¬ ∀ x, Q x → x ∈ C.verts) →
  (∃ (S : V n → Prop) (r : Nat) (_cd : G.ComponentDecomp U S r),
    (∀ x, S x → U x) ∧ cardV n S = 2 ∧ 3 ≤ r) ∨
  (∃ s s1 s2 s3 : V n,
    U s ∧ U s1 ∧ U s2 ∧ U s3 ∧
    [s, s1, s2, s3].Nodup ∧
    G.IsVertexCutIn U (fun v => v = s ∨ v = s1) ∧
    G.IsVertexCutIn U (fun v => v = s ∨ v = s2) ∧
    G.IsVertexCutIn U (fun v => v = s ∨ v = s3)) ∨
  (∃ s11 s21 s12 s22 s13 s23 : V n,
    let Sset : V n → Prop := fun v => v ∈ [s11, s21, s12, s22, s13, s23]
    (∀ v, Sset v → U v) ∧
    [s11, s21, s12, s22, s13, s23].Nodup ∧
    G.IsVertexCutIn U (fun v => v = s11 ∨ v = s21) ∧
    G.IsVertexCutIn U (fun v => v = s12 ∨ v = s22) ∧
    G.IsVertexCutIn U (fun v => v = s13 ∨ v = s23) ∧
    (∀ u w,
      ((u = s11 ∧ (w = s22 ∨ w = s23)) ∨
       (u = s12 ∧ (w = s21 ∨ w = s23)) ∨
       (u = s13 ∧ (w = s21 ∨ w = s22))) →
      ¬ G.adj u w ∧
      ∀ x y, U x → ¬ Sset x → G.adj u x → U y → ¬ Sset y → G.adj y w →
        ¬ G.ReachIn (fun z => U z ∧ ¬ Sset z) x y))

namespace BipGraph

section CubicZetaAndFullResolution
variable {n : Nat}

private theorem degree_three_deletion_cycle_A (G : BipGraph n)
    (hb : G.IsBrace) (hn4 : 4 ≤ n) (a0 : Fin n) (hdeg : G.deg (.inl a0) = 3)
    (hgood : ¬ G.HasDegreeThreeObstruction (.inl a0))
    (Q : V n → Prop) (hQU : ∀ x, Q x → x ≠ .inl a0) (hQcard : cardV n Q = 3) :
    ∃ C : G.SimpleCycle, (∀ x ∈ C.verts, x ≠ .inl a0) ∧ ∀ x, Q x → x ∈ C.verts := by
  exact Classical.byContradiction fun hno => by
    let v : V n := .inl a0
    let U : V n → Prop := fun z => z ≠ v
    have hext2 : G.IsMExtendable 2 := G.isBrace_two_extendable_of_n_ge_three hb (by omega)
    have hU_ge2 : ∀ S : V n → Prop, G.IsVertexCutIn U S → 2 ≤ cardV n S := by
      intro S hcut
      let S' : V n → Prop := fun z => S z ∨ z = v
      have hS'cut : G.IsVertexCut S' := by
        rcases hcut with ⟨x, y, hxv, hnx, hyv, hny, hnr⟩
        refine ⟨x, y, trivial, fun h => h.elim hnx hxv, trivial, fun h => h.elim hny hyv, fun hr => hnr ?_⟩
        exact G.reachIn_mono (fun z ⟨_, hns'⟩ => ⟨fun e => hns' (Or.inr e), fun hs => hns' (Or.inl hs)⟩) hr
      have h3 := G.brace_three_connected hb (by omega) S' hS'cut
      have hle : cardV n S' ≤ cardV n S + 1 := by
        have hu := cardV_union_add_inter S (fun z => z = v)
        rw [cardV_singleton] at hu
        dsimp only [S']; omega
      omega
    have hκU : G.HasConnectivityIn U 2 := by
      refine ⟨hU_ge2, Classical.byContradiction fun hnone => ?_⟩
      apply hno
      apply G.dirac_three_vertices_cycle hQU hQcard
      intro S hcut
      apply Classical.byContradiction; intro hlt
      let S' : V n → Prop := fun z => U z ∧ S z
      have hc : G.IsVertexCutIn U S' := by
        rcases hcut with ⟨x,y,hx,hxS,hy,hyS,hn⟩
        refine ⟨x,y,hx,fun h => hxS h.2,hy,fun h => hyS h.2,fun hr => hn ?_⟩
        exact G.reachIn_mono (fun z ⟨hz,hnz⟩ => ⟨hz,fun hs => hnz ⟨hz,hs⟩⟩) hr
      have hle : cardV n S' ≤ cardV n S := cardV_mono (fun _ h => h.2)
      have := hU_ge2 S' hc
      exact hnone ⟨S',fun _ h => h.1,hc,by omega⟩
    have hno_cyc : ∃ Q' : V n → Prop, (∀ x, Q' x → U x) ∧ cardV n Q' = 3 ∧
        ∀ C : G.SimpleCycle, (∀ x ∈ C.verts, U x) → ¬ ∀ x, Q' x → x ∈ C.verts :=
      ⟨Q, hQU, hQcard, fun C hCU hCQ => hno ⟨C, hCU, hCQ⟩⟩
    have htwo_cut : ∀ x y : V n, U x → U y → x ≠ y →
        G.IsVertexCutIn U (fun z => z = x ∨ z = y) →
        ∃ bstar : Fin n, G.adjAB a0 bstar ∧
          ∀ z : V n, G.adj (.inr bstar) z ↔ z = v ∨ z = x ∨ z = y := by
      intro x y hxU hyU hxy hcut
      rcases hcut with ⟨p, q, hpU, hnp, hqU, hnq, hnr⟩
      let W : V n → Prop := fun z => z = v ∨ z = x ∨ z = y
      have hW_card : cardV n W = 3 := by
        have hd1 : ∀ z, ¬ (z = x ∧ z = y) := fun _ ⟨e1, e2⟩ => hxy (e1.symm.trans e2)
        have hd2 : ∀ z, ¬ (z = v ∧ (z = x ∨ z = y)) := by
          rintro z ⟨e1, e2 | e2⟩
          · exact hxU (e2.symm.trans e1)
          · exact hyU (e2.symm.trans e1)
        have hu1 := cardV_union_disjoint hd1
        have hu2 := cardV_union_disjoint hd2
        rw [cardV_singleton, cardV_singleton] at hu1
        rw [cardV_singleton] at hu2
        dsimp only [W]; omega
      have hnWp : ¬ W p := by rintro (h | h | h); exact hpU h; exact hnp (Or.inl h); exact hnp (Or.inr h)
      have hnWq : ¬ W q := by rintro (h | h | h); exact hqU h; exact hnq (Or.inl h); exact hnq (Or.inr h)
      let D : V n → Prop := G.CompOf (fun _ => True) W p
      let R : V n → Prop := fun z => ¬ W z ∧ ¬ D z
      have hDR_q : ¬ D q := fun hr => hnr (G.reachIn_mono (fun z ⟨_, hnzW⟩ =>
        ⟨fun e => hnzW (Or.inl e), fun h => hnzW (Or.inr h)⟩) hr)
      have hPart : ∀ z, D z ∨ R z ∨ W z := fun z => by
        by_cases hW : W z; exact Or.inr (Or.inr hW)
        by_cases hD : D z; exact Or.inl hD
        exact Or.inr (Or.inl ⟨hW, hD⟩)
      have htriv := G.theorem_brace_three_cut_trivial_A hb hn4 hW_card hPart
        (fun _ ⟨hD, _, hnD⟩ => hnD hD)
        (fun _ ⟨hD, hW⟩ => (G.compOf_subset hD).2 hW)
        (fun _ ⟨⟨hnW, _⟩, hW⟩ => hnW hW)
        (fun x' y' hx' hy' hadj => hy'.2 (G.compOf_closed hx' trivial hy'.1 hadj))
        ⟨p, G.compOf_mem_self trivial hnWp⟩ ⟨q, hnWq, hDR_q⟩
      have hWA : ∀ b, ¬ W (.inr b) := by
        rcases htriv.1 with h | h
        · exact h
        · exact False.elim (h a0 (Or.inl rfl))
      rcases htriv.2 hWA with ⟨bstar, hadjb, _⟩
      exact ⟨bstar, (hadjb v).mpr (Or.inl rfl), hadjb⟩
    rcases watkins_mesner_theorem_2 G U hκU hno_cyc with hWM1 | hWM2 | hWM3
    · -- Refute Type I via `theorem_brace_three_cut_trivial_A` + Plummer `+2` on `{b0, b1} ⊆ B`.
      rcases hWM1 with ⟨S, r, cd, hSU, hScard, hr3⟩
      let W : V n → Prop := fun z => S z ∨ z = v
      let cdW := G.componentDecomp_of_del_vertex v cd
      have hnSv : ¬ S v := fun h => hSU v h rfl
      have hW_card : cardV n W = 3 := by
        have hu := cardV_union_disjoint (P := S) (Q := fun z => z = v) (fun _ ⟨h1, e⟩ => hnSv (e ▸ h1))
        rw [cardV_singleton] at hu; dsimp only [W]; omega
      let i0 : Fin r := ⟨0, by omega⟩
      let i1 : Fin r := ⟨1, by omega⟩
      let i2 : Fin r := ⟨2, by omega⟩
      have hi01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp only [i0, i1] at this; omega
      have hi02 : i0 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp only [i0, i2] at this; omega
      have hi12 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp only [i1, i2] at this; omega
      have hcomp_singleton : ∀ idx ja jb : Fin r, idx ≠ ja → idx ≠ jb → ja ≠ jb →
          ∃ b0 : Fin n, (∀ z, G.adj (.inr b0) z ↔ W z) ∧ ∀ z, cdW.CompPiece idx z ↔ z = .inr b0 := by
        intro idx ja jb hia hib hab
        let D : V n → Prop := cdW.CompPiece idx
        let R : V n → Prop := fun z => ¬ W z ∧ ¬ D z
        have hPart : ∀ z, D z ∨ R z ∨ W z := fun z => by
          by_cases hW : W z; exact Or.inr (Or.inr hW)
          by_cases hD : D z; exact Or.inl hD
          exact Or.inr (Or.inl ⟨hW, hD⟩)
        have hNoEdge : ∀ x y, D x → R y → ¬ G.adj x y := fun x y hx hy hadj => by
          rcases cdW.piece_closed idx hx trivial hadj with hW | hD
          · exact hy.1 hW
          · exact hy.2 hD
        have hRa : R (cdW.reps ja) := ⟨(cdW.mem ja).2, fun hD =>
          hia (cdW.disjoint idx ja hD)⟩
        have hRb : R (cdW.reps jb) := ⟨(cdW.mem jb).2, fun hD =>
          hib (cdW.disjoint idx jb hD)⟩
        have hne_ab : cdW.reps ja ≠ cdW.reps jb := fun heq =>
          hab (cdW.disjoint ja jb (by rw [heq]; exact G.compOf_mem_self (cdW.mem jb).1 (cdW.mem jb).2))
        have htriv := G.theorem_brace_three_cut_trivial_A hb hn4 hW_card hPart
          (fun _ ⟨hD, _, hnD⟩ => hnD hD)
          (fun _ ⟨hD, hW⟩ => (G.compOf_subset hD).2 hW)
          (fun _ ⟨⟨hnW, _⟩, hW⟩ => hnW hW)
          hNoEdge (cdW.piece_nonempty idx) ⟨cdW.reps ja, hRa⟩
        have hWA : ∀ b, ¬ W (.inr b) := by
          rcases htriv.1 with h | h; exact h; exact False.elim (h a0 (Or.inr rfl))
        rcases htriv.2 hWA with ⟨b0, hadj0, hsing⟩
        rcases hsing with hDs | hRs
        · exact ⟨b0, hadj0, hDs⟩
        · exfalso
          exact hne_ab (((hRs _).mp hRa).trans ((hRs _).mp hRb).symm)
      rcases hcomp_singleton i0 i1 i2 hi01 hi02 hi12 with ⟨b0, hadj0, hD0⟩
      rcases hcomp_singleton i1 i0 i2 hi01.symm hi12 hi02 with ⟨b1, hadj1, hD1⟩
      have hb01 : b0 ≠ b1 := fun heq => by
        have hm0 : cdW.CompPiece i0 (.inr b0) := (hD0 _).mpr rfl
        have hm1 : cdW.CompPiece i1 (.inr b0) := (hD1 _).mpr (congrArg Sum.inr heq)
        exact hi01 (cdW.piece_disjoint hm0 hm1)
      let T2 : Fin n → Prop := fun b => b = b0 ∨ b = b1
      have hT2_card : cardFin n T2 = 2 := by
        have hu := cardFin_union_disjoint (P := fun b => b = b0) (Q := fun b => b = b1)
          (fun _ ⟨e1, e2⟩ => hb01 (e1.symm.trans e2))
        rw [cardFin_singleton, cardFin_singleton] at hu; exact hu
      have hexp := G.lemma_6_0_plummer_expansion_B (m := 2) (by omega) hb.1 (by omega) (by omega) hext2
        T2 (by omega) (by omega)
      have hsub : cardFin n (fun a => ∃ b, T2 b ∧ G.adjAB a b) ≤ cardV n W := by
        have h1 : cardFin n (fun a => ∃ b, T2 b ∧ G.adjAB a b) ≤ cardFin n (fun a => W (.inl a)) := by
          apply cardFin_mono
          rintro a ⟨b, rfl | rfl, hadj⟩
          · exact (hadj0 (.inl a)).mp ((G.adj_inr_inl b a).mpr hadj)
          · exact (hadj1 (.inl a)).mp ((G.adj_inr_inl b a).mpr hadj)
        have h2 := cardV_eq_add W
        omega
      omega
    · -- Type II gives the common second neighbor of three degree-three vertices.
      rcases hWM2 with ⟨s, s1, s2, s3, hsU, hs1U, hs2U, hs3U, hnd, hc1, hc2, hc3⟩
      have hs_s1 : s ≠ s1 := by rw [List.nodup_cons] at hnd; intro e; exact hnd.1 (by simp [e])
      have hs_s2 : s ≠ s2 := by rw [List.nodup_cons] at hnd; intro e; exact hnd.1 (by simp [e])
      have hs_s3 : s ≠ s3 := by rw [List.nodup_cons] at hnd; intro e; exact hnd.1 (by simp [e])
      have hs1_s2 : s1 ≠ s2 := by
        have h1 := (List.nodup_cons.mp hnd).2
        rw [List.nodup_cons] at h1; intro e; exact h1.1 (by simp [e])
      have hs1_s3 : s1 ≠ s3 := by
        have h1 := (List.nodup_cons.mp hnd).2
        rw [List.nodup_cons] at h1; intro e; exact h1.1 (by simp [e])
      have hs2_s3 : s2 ≠ s3 := by
        have h1 := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
        rw [List.nodup_cons] at h1; intro e; exact h1.1 (by simp [e])
      rcases htwo_cut s s1 hsU hs1U hs_s1 hc1 with ⟨y1, ha0_y1, hy1_iff⟩
      rcases htwo_cut s s2 hsU hs2U hs_s2 hc2 with ⟨y2, ha0_y2, hy2_iff⟩
      rcases htwo_cut s s3 hsU hs3U hs_s3 hc3 with ⟨y3, ha0_y3, hy3_iff⟩
      have hy12 : y1 ≠ y2 := fun e => by
        have h := (hy1_iff s2).mp (by rw [e]; exact (hy2_iff s2).mpr (Or.inr (Or.inr rfl)))
        rcases h with h' | h' | h'
        · exact hs2U h'
        · exact hs_s2 h'.symm
        · exact hs1_s2 h'.symm
      have hy13 : y1 ≠ y3 := fun e => by
        have h := (hy1_iff s3).mp (by rw [e]; exact (hy3_iff s3).mpr (Or.inr (Or.inr rfl)))
        rcases h with h' | h' | h'
        · exact hs3U h'
        · exact hs_s3 h'.symm
        · exact hs1_s3 h'.symm
      have hy23 : y2 ≠ y3 := fun e => by
        have h := (hy2_iff s3).mp (by rw [e]; exact (hy3_iff s3).mpr (Or.inr (Or.inr rfl)))
        rcases h with h' | h' | h'
        · exact hs3U h'
        · exact hs_s3 h'.symm
        · exact hs2_s3 h'.symm
      have hs_A : ∃ as : Fin n, s = .inl as := by
        have hadj := (hy1_iff s).mpr (Or.inr (Or.inl rfl))
        cases hs : s with
        | inl as => exact ⟨as, rfl⟩
        | inr bs => rw [hs] at hadj; exact False.elim hadj
      rcases hs_A with ⟨as, rfl⟩
      have ha0s : a0 ≠ as := fun e => hsU (congrArg Sum.inl e.symm)
      have hnb_set : ∀ ax : Fin n, G.deg (.inl ax) = 3 →
          G.adjAB ax y1 → G.adjAB ax y2 → G.adjAB ax y3 →
          ∀ b : Fin n, G.adjAB ax b → b = y1 ∨ b = y2 ∨ b = y3 := by
        intro ax hdx h1 h2 h3 b hadj
        let Y3 : Fin n → Prop := fun y => y = y1 ∨ y = y2 ∨ y = y3
        have hY3_sub : ∀ y, Y3 y → G.adjAB ax y := by rintro y (rfl | rfl | rfl) <;> assumption
        have hY3_card : cardFin n Y3 = 3 := by
          have hd1 : ∀ y : Fin n, ¬ (y = y2 ∧ y = y3) := fun _ ⟨e1, e2⟩ => hy23 (e1.symm.trans e2)
          have hd2 : ∀ y : Fin n, ¬ (y = y1 ∧ (y = y2 ∨ y = y3)) := by
            rintro y ⟨e1, e2 | e2⟩
            · exact hy12 (e1.symm.trans e2)
            · exact hy13 (e1.symm.trans e2)
          have hu1 := cardFin_union_disjoint hd1
          have hu2 := cardFin_union_disjoint hd2
          rw [cardFin_singleton, cardFin_singleton] at hu1
          rw [cardFin_singleton] at hu2
          dsimp only [Y3]; omega
        exact Classical.byContradiction fun hn => by
          have hlt := cardFin_strict_mono hY3_sub ⟨b, hn, hadj⟩
          have hd : cardFin n (fun y => G.adjAB ax y) = 3 := by simpa [deg_inl, degA] using hdx
          exact absurd (Nat.lt_of_lt_of_eq hlt hd) (by rw [hY3_card]; decide)
      have has_y1 : G.adjAB as y1 := G.adj_symm ((hy1_iff (.inl as)).mpr (Or.inr (Or.inl rfl)))
      have has_y2 : G.adjAB as y2 := G.adj_symm ((hy2_iff (.inl as)).mpr (Or.inr (Or.inl rfl)))
      have has_y3 : G.adjAB as y3 := G.adj_symm ((hy3_iff (.inl as)).mpr (Or.inr (Or.inl rfl)))
      have hnbr_a0 := hnb_set a0 hdeg ha0_y1 ha0_y2 ha0_y3
      have middle (b : Fin n) (t : V n) (ht : U t) (hst : (.inl as : V n) ≠ t)
          (hb' : ∀ z : V n, G.adj (.inr b) z ↔ z = v ∨ z = .inl as ∨ z = t) :
          G.deg (.inr b) = 3 := by
        change cardV n (fun z => G.adj (.inr b) z) = 3
        rw [cardV_congr hb']
        exact cardV_three_distinct hsU.symm ht.symm hst
      apply hgood
      refine ⟨.inl as, hsU, ?_⟩
      intro y hy
      cases y with
      | inl _ => exact False.elim hy
      | inr b =>
        rcases hnbr_a0 b hy with rfl | rfl | rfl
        · exact ⟨middle _ _ hs1U hs_s1 hy1_iff,has_y1⟩
        · exact ⟨middle _ _ hs2U hs_s2 hy2_iff,has_y2⟩
        · exact ⟨middle _ _ hs3U hs_s3 hy3_iff,has_y3⟩
    · -- Refute Type III via Single-Span + Closure-Cut + `theorem_brace_three_cut_no_two_nonsingleton`.
      rcases hWM3 with ⟨s11, s21, s12, s22, s13, s23, hS_U, hS_nd, hc1, hc2, hc3, hIII⟩
      dsimp only at hS_U hIII
      let SL : List (V n) := [s11, s21, s12, s22, s13, s23]
      let Sset : V n → Prop := fun z => z ∈ SL
      have hSL_len : SL.length = 6 := rfl
      have hne_idx : ∀ i j : Fin 6, i ≠ j → SL[i.1] ≠ SL[j.1] := fun i j hij heq =>
        hij (Fin.ext (nodup_getElem_inj' hS_nd i.2 j.2 heq))
      have hs11_21 : s11 ≠ s21 := hne_idx 0 1 (by decide)
      have hs12_22 : s12 ≠ s22 := hne_idx 2 3 (by decide)
      have hs13_23 : s13 ≠ s23 := hne_idx 4 5 (by decide)
      have hs11_12 : s11 ≠ s12 := hne_idx 0 2 (by decide)
      have hv_nS : ∀ z, Sset z → z ≠ v := fun z hz => hS_U z hz
      rcases htwo_cut s11 s21 (hv_nS s11 (by simp [Sset, SL])) (hv_nS s21 (by simp [Sset, SL])) hs11_21 hc1 with
        ⟨y1, ha0_y1, hy1_iff⟩
      rcases htwo_cut s12 s22 (hv_nS s12 (by simp [Sset, SL])) (hv_nS s22 (by simp [Sset, SL])) hs12_22 hc2 with
        ⟨y2, ha0_y2, hy2_iff⟩
      rcases htwo_cut s13 s23 (hv_nS s13 (by simp [Sset, SL])) (hv_nS s23 (by simp [Sset, SL])) hs13_23 hc3 with
        ⟨y3, ha0_y3, hy3_iff⟩
      have hy12 : y1 ≠ y2 := fun e => by
        have h := (hy1_iff s12).mp (by rw [e]; exact (hy2_iff s12).mpr (Or.inr (Or.inl rfl)))
        rcases h with h' | h' | h'
        · exact hv_nS s12 (by simp [Sset, SL]) h'
        · exact hs11_12 h'.symm
        · exact hne_idx 1 2 (by decide) h'.symm
      have hy13 : y1 ≠ y3 := fun e => by
        have h := (hy1_iff s13).mp (by rw [e]; exact (hy3_iff s13).mpr (Or.inr (Or.inl rfl)))
        rcases h with h' | h' | h'
        · exact hv_nS s13 (by simp [Sset, SL]) h'
        · exact hne_idx 0 4 (by decide) h'.symm
        · exact hne_idx 1 4 (by decide) h'.symm
      have hy23 : y2 ≠ y3 := fun e => by
        have h := (hy2_iff s13).mp (by rw [e]; exact (hy3_iff s13).mpr (Or.inr (Or.inl rfl)))
        rcases h with h' | h' | h'
        · exact hv_nS s13 (by simp [Sset, SL]) h'
        · exact hne_idx 2 4 (by decide) h'.symm
        · exact hne_idx 3 4 (by decide) h'.symm
      have hSset_A : ∀ z, Sset z → isPartA z := by
        intro z hz
        simp only [Sset, SL, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
        · have h := (hy1_iff z).mpr (Or.inr (Or.inl rfl)); cases z with | inl _ => trivial | inr _ => exact h
        · have h := (hy1_iff z).mpr (Or.inr (Or.inr rfl)); cases z with | inl _ => trivial | inr _ => exact h
        · have h := (hy2_iff z).mpr (Or.inr (Or.inl rfl)); cases z with | inl _ => trivial | inr _ => exact h
        · have h := (hy2_iff z).mpr (Or.inr (Or.inr rfl)); cases z with | inl _ => trivial | inr _ => exact h
        · have h := (hy3_iff z).mpr (Or.inr (Or.inl rfl)); cases z with | inl _ => trivial | inr _ => exact h
        · have h := (hy3_iff z).mpr (Or.inr (Or.inr rfl)); cases z with | inl _ => trivial | inr _ => exact h
      let T : V n → Prop := fun z => z = .inr y1 ∨ z = .inr y2 ∨ z = .inr y3
      have hT_card : cardV n T = 3 := by
        have hd1 : ∀ z : V n, ¬ (z = .inr y2 ∧ z = .inr y3) :=
          fun _ ⟨e1, e2⟩ => hy23 (Sum.inr.inj (e1.symm.trans e2))
        have hd2 : ∀ z : V n, ¬ (z = .inr y1 ∧ (z = .inr y2 ∨ z = .inr y3)) := by
          rintro z ⟨e1, e2 | e2⟩
          · exact hy12 (Sum.inr.inj (e1.symm.trans e2))
          · exact hy13 (Sum.inr.inj (e1.symm.trans e2))
        have hu1 := cardV_union_disjoint hd1
        have hu2 := cardV_union_disjoint hd2
        rw [cardV_singleton, cardV_singleton] at hu1
        rw [cardV_singleton] at hu2
        dsimp only [T]; omega
      have hv_nbr_T : ∀ z : V n, G.adj v z → T z := by
        have hT_sub : ∀ z, T z → G.adj v z := by
          rintro z (rfl | rfl | rfl)
          · exact ha0_y1
          · exact ha0_y2
          · exact ha0_y3
        intro z hadj
        exact Classical.byContradiction fun hnz => by
          have hlt := cardV_strict_mono hT_sub ⟨z, hnz, hadj⟩
          have hd : cardV n (fun w => G.adj v w) = 3 := hdeg
          exact absurd (Nat.lt_of_lt_of_eq hlt hd) (by rw [hT_card]; decide)
      let U' : V n → Prop := fun z => U z ∧ ¬ T z
      let S1 : V n → Prop := fun z => z = s11 ∨ z = s12 ∨ z = s13
      let S2 : V n → Prop := fun z => z = s21 ∨ z = s22 ∨ z = s23
      have hS_split : ∀ z, Sset z ↔ S1 z ∨ S2 z := fun z => by
        simp only [Sset, SL, S1, S2, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro (h | h | h | h | h | h) <;> simp [h]
        · rintro ((h | h | h) | (h | h | h)) <;> simp [h]
      have hT_nbr_S : ∀ z w : V n, T z → U w → G.adj z w → Sset w := by
        rintro z w (rfl | rfl | rfl) hwU hadj
        · rcases (hy1_iff w).mp hadj with hwv | h1 | h2
          · exact False.elim (hwU hwv)
          · rw [h1]; simp [Sset, SL]
          · rw [h2]; simp [Sset, SL]
        · rcases (hy2_iff w).mp hadj with hwv | h1 | h2
          · exact False.elim (hwU hwv)
          · rw [h1]; simp [Sset, SL]
          · rw [h2]; simp [Sset, SL]
        · rcases (hy3_iff w).mp hadj with hwv | h1 | h2
          · exact False.elim (hwU hwv)
          · rw [h1]; simp [Sset, SL]
          · rw [h2]; simp [Sset, SL]
      have hSset_nadj : ∀ a b : V n, Sset a → Sset b → ¬ G.adj a b := by
        intro a b ha hb_s hadj
        have haA := hSset_A a ha
        have hbA := hSset_A b hb_s
        cases a with | inr _ => exact haA | inl _ => cases b with | inr _ => exact hbA | inl _ => exact hadj
      have hsingle_span : ∀ u w : V n, S1 u → S2 w →
          ∀ x y : V n, U' x → ¬ Sset x → G.adj u x → U' y → ¬ Sset y → G.adj y w →
            ¬ G.ReachIn (fun z => U' z ∧ ¬ Sset z) x y := by
        have hmatch_pair : ∀ (sm1 sm2 s1a s1b s2a s2b : V n),
            sm1 ≠ sm2 →
            (∀ z, Sset z ↔ z = sm1 ∨ z = sm2 ∨ z = s1a ∨ z = s1b ∨ z = s2a ∨ z = s2b) →
            (∀ q x' y', (q = s2a ∨ q = s2b) → U x' → ¬ Sset x' → G.adj sm1 x' →
              U y' → ¬ Sset y' → G.adj y' q → ¬ G.ReachIn (fun z => U z ∧ ¬ Sset z) x' y') →
            (∀ p x' y', (p = s1a ∨ p = s1b) → U x' → ¬ Sset x' → G.adj p x' →
              U y' → ¬ Sset y' → G.adj y' sm2 → ¬ G.ReachIn (fun z => U z ∧ ¬ Sset z) x' y') →
            ∀ x' y' : V n, U' x' → ¬ Sset x' → G.adj sm1 x' → U' y' → ¬ Sset y' → G.adj y' sm2 →
              ¬ G.ReachIn (fun z => U' z ∧ ¬ Sset z) x' y' := by
          intro sm1 sm2 s1a s1b s2a s2b hsm12 hS_eq hno_L hno_R x' y' hxU' hnxS hadj1 hyU' hnyS hadj2 hrx'
          have hr0 : G.ReachIn (fun z => U z ∧ ¬ Sset z) x' y' :=
            G.reachIn_mono (fun _ ⟨⟨hzU, _⟩, hnzS⟩ => ⟨hzU, hnzS⟩) hrx'
          let K : V n → Prop := G.ReachIn (fun z => U z ∧ ¬ Sset z) x'
          have hxK : K x' := ReachIn.refl ⟨hxU'.1, hnxS⟩
          have hyK : K y' := hr0
          have hK_sub : ∀ z, K z → U z ∧ ¬ Sset z := fun _ hz => G.reachIn_snd_mem hz
          have hK_no_T : ∀ z, K z → ¬ T z := by
            intro z hz
            cases hz with
            | refl => exact hxU'.2
            | step hw _ hadj_wz =>
              exact fun hTz => (hK_sub _ hw).2 (hT_nbr_S z _ hTz (hK_sub _ hw).1 (G.adj_symm hadj_wz))
          have hsm1_S : Sset sm1 := (hS_eq sm1).mpr (Or.inl rfl)
          have hsm2_S : Sset sm2 := (hS_eq sm2).mpr (Or.inr (Or.inl rfl))
          have hsm1_v : sm1 ≠ v := hv_nS sm1 hsm1_S
          have hsm2_v : sm2 ≠ v := hv_nS sm2 hsm2_S
          let Wm : V n → Prop := fun z => z = v ∨ z = sm1 ∨ z = sm2
          have hWm_card : cardV n Wm = 3 := by
            have hd1 : ∀ z, ¬ (z = sm1 ∧ z = sm2) := fun _ ⟨e1, e2⟩ => hsm12 (e1.symm.trans e2)
            have hd2 : ∀ z, ¬ (z = v ∧ (z = sm1 ∨ z = sm2)) := by
              rintro z ⟨e1, e2 | e2⟩
              · exact hsm1_v (e2.symm.trans e1)
              · exact hsm2_v (e2.symm.trans e1)
            have hu1 := cardV_union_disjoint hd1
            have hu2 := cardV_union_disjoint hd2
            rw [cardV_singleton, cardV_singleton] at hu1
            rw [cardV_singleton] at hu2
            dsimp only [Wm]; omega
          let D : V n → Prop := K
          let R : V n → Prop := fun z => ¬ Wm z ∧ ¬ D z
          have hPart : ∀ z, D z ∨ R z ∨ Wm z := fun z => by
            by_cases hW : Wm z
            · exact Or.inr (Or.inr hW)
            · by_cases hD : D z
              · exact Or.inl hD
              · exact Or.inr (Or.inl ⟨hW, hD⟩)
          have hDR : ∀ z, ¬ (D z ∧ R z) := fun _ ⟨hD, _, hnD⟩ => hnD hD
          have hDW : ∀ z, ¬ (D z ∧ Wm z) := by
            rintro z ⟨hzK, rfl | rfl | rfl⟩
            · exact (hK_sub _ hzK).1 rfl
            · exact (hK_sub _ hzK).2 hsm1_S
            · exact (hK_sub _ hzK).2 hsm2_S
          have hRW : ∀ z, ¬ (R z ∧ Wm z) := fun _ ⟨⟨hnW, _⟩, hW⟩ => hnW hW
          have hNoEdge : ∀ a b, D a → R b → ¬ G.adj a b := by
            intro a b ha hbR hadj
            have hbU : U b := fun hbv => hbR.1 (Or.inl hbv)
            by_cases hbS : Sset b
            · rcases (hS_eq b).mp hbS with rfl | rfl | rfl | rfl | rfl | rfl
              · exact hbR.1 (Or.inr (Or.inl rfl))
              · exact hbR.1 (Or.inr (Or.inr rfl))
              · exact hno_R b a y' (Or.inl rfl) (hK_sub a ha).1 (hK_sub a ha).2 (G.adj_symm hadj)
                  hyU'.1 hnyS hadj2 (G.reachIn_trans (G.reachIn_symm ha) hyK)
              · exact hno_R b a y' (Or.inr rfl) (hK_sub a ha).1 (hK_sub a ha).2 (G.adj_symm hadj)
                  hyU'.1 hnyS hadj2 (G.reachIn_trans (G.reachIn_symm ha) hyK)
              · exact hno_L b x' a (Or.inl rfl) hxU'.1 hnxS hadj1 (hK_sub a ha).1 (hK_sub a ha).2 hadj ha
              · exact hno_L b x' a (Or.inr rfl) hxU'.1 hnxS hadj1 (hK_sub a ha).1 (hK_sub a ha).2 hadj ha
            · exact hbR.2 (ReachIn.step ha ⟨hbU, hbS⟩ hadj)
          have hWm_A : ∀ b : Fin n, ¬ Wm (.inr b) := by
            rintro b (h | h | h)
            · exact Sum.inr_ne_inl h
            · have hA := hSset_A sm1 hsm1_S; rw [← h] at hA; exact hA
            · have hA := hSset_A sm2 hsm2_S; rw [← h] at hA; exact hA
          have hR_y1 : R (.inr y1) := ⟨hWm_A y1, fun h => hK_no_T _ h (Or.inl rfl)⟩
          have hR_y2 : R (.inr y2) := ⟨hWm_A y2, fun h => hK_no_T _ h (Or.inr (Or.inl rfl))⟩
          have htriv := G.theorem_brace_three_cut_trivial_A hb hn4 hWm_card hPart hDR hDW hRW hNoEdge
            ⟨x', hxK⟩ ⟨.inr y1, hR_y1⟩
          rcases htriv.2 hWm_A with ⟨b0, hadjb0, hDs | hRs⟩
          · have ex : x' = .inr b0 := (hDs x').mp hxK
            have hadj_vb0 : G.adj v (.inr b0) := G.adj_symm ((hadjb0 v).mpr (Or.inl rfl))
            have hTb0 : T (.inr b0) := hv_nbr_T (.inr b0) hadj_vb0
            exact hxU'.2 (ex ▸ hTb0)
          · have e1 : (.inr y1 : V n) = .inr b0 := (hRs (.inr y1)).mp hR_y1
            have e2 : (.inr y2 : V n) = .inr b0 := (hRs (.inr y2)).mp hR_y2
            exact hy12 (Sum.inr.inj (e1.trans e2.symm))
        intro u w hu1 hw2 x y hxU' hnxS hadj_ux hyU' hnyS hadj_yw hrx
        rcases hu1 with hu_eq | hu_eq | hu_eq <;> rcases hw2 with hw_eq | hw_eq | hw_eq <;>
          (rw [hu_eq] at hadj_ux; rw [hw_eq] at hadj_yw)
        · exact hmatch_pair s11 s21 s12 s13 s22 s23 hs11_21
            (fun z => by simp only [Sset, SL, List.mem_cons, List.not_mem_nil, or_false]; constructor <;> rintro (h | h | h | h | h | h) <;> simp [h])
            (fun q x' y' hq hx hnxs hux hy hnys hyq => by
              rcases hq with hq | hq
              · rw [hq] at hyq; exact (hIII s11 s22 (Or.inl ⟨rfl, Or.inl rfl⟩)).2 x' y' hx hnxs hux hy hnys hyq
              · rw [hq] at hyq; exact (hIII s11 s23 (Or.inl ⟨rfl, Or.inr rfl⟩)).2 x' y' hx hnxs hux hy hnys hyq)
            (fun p x' y' hp hx hnxs hpx hy hnys hyw => by
              rcases hp with hp | hp
              · rw [hp] at hpx; exact (hIII s12 s21 (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))).2 x' y' hx hnxs hpx hy hnys hyw
              · rw [hp] at hpx; exact (hIII s13 s21 (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩))).2 x' y' hx hnxs hpx hy hnys hyw)
            x y hxU' hnxS hadj_ux hyU' hnyS hadj_yw hrx
        · exact (hIII s11 s22 (Or.inl ⟨rfl, Or.inl rfl⟩)).2 x y hxU'.1 hnxS hadj_ux hyU'.1 hnyS hadj_yw
            (G.reachIn_mono (fun _ ⟨⟨hU, _⟩, hS⟩ => ⟨hU, hS⟩) hrx)
        · exact (hIII s11 s23 (Or.inl ⟨rfl, Or.inr rfl⟩)).2 x y hxU'.1 hnxS hadj_ux hyU'.1 hnyS hadj_yw
            (G.reachIn_mono (fun _ ⟨⟨hU, _⟩, hS⟩ => ⟨hU, hS⟩) hrx)
        · exact (hIII s12 s21 (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))).2 x y hxU'.1 hnxS hadj_ux hyU'.1 hnyS hadj_yw
            (G.reachIn_mono (fun _ ⟨⟨hU, _⟩, hS⟩ => ⟨hU, hS⟩) hrx)
        · exact hmatch_pair s12 s22 s11 s13 s21 s23 hs12_22
            (fun z => by simp only [Sset, SL, List.mem_cons, List.not_mem_nil, or_false]; constructor <;> rintro (h | h | h | h | h | h) <;> simp [h])
            (fun q x' y' hq hx hnxs hux hy hnys hyq => by
              rcases hq with hq | hq
              · rw [hq] at hyq; exact (hIII s12 s21 (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))).2 x' y' hx hnxs hux hy hnys hyq
              · rw [hq] at hyq; exact (hIII s12 s23 (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))).2 x' y' hx hnxs hux hy hnys hyq)
            (fun p x' y' hp hx hnxs hpx hy hnys hyw => by
              rcases hp with hp | hp
              · rw [hp] at hpx; exact (hIII s11 s22 (Or.inl ⟨rfl, Or.inl rfl⟩)).2 x' y' hx hnxs hpx hy hnys hyw
              · rw [hp] at hpx; exact (hIII s13 s22 (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩))).2 x' y' hx hnxs hpx hy hnys hyw)
            x y hxU' hnxS hadj_ux hyU' hnyS hadj_yw hrx
        · exact (hIII s12 s23 (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))).2 x y hxU'.1 hnxS hadj_ux hyU'.1 hnyS hadj_yw
            (G.reachIn_mono (fun _ ⟨⟨hU, _⟩, hS⟩ => ⟨hU, hS⟩) hrx)
        · exact (hIII s13 s21 (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩))).2 x y hxU'.1 hnxS hadj_ux hyU'.1 hnyS hadj_yw
            (G.reachIn_mono (fun _ ⟨⟨hU, _⟩, hS⟩ => ⟨hU, hS⟩) hrx)
        · exact (hIII s13 s22 (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩))).2 x y hxU'.1 hnxS hadj_ux hyU'.1 hnyS hadj_yw
            (G.reachIn_mono (fun _ ⟨⟨hU, _⟩, hS⟩ => ⟨hU, hS⟩) hrx)
        · exact hmatch_pair s13 s23 s11 s12 s21 s22 hs13_23
            (fun z => by simp only [Sset, SL, List.mem_cons, List.not_mem_nil, or_false]; constructor <;> rintro (h | h | h | h | h | h) <;> simp [h])
            (fun q x' y' hq hx hnxs hux hy hnys hyq => by
              rcases hq with hq | hq
              · rw [hq] at hyq; exact (hIII s13 s21 (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩))).2 x' y' hx hnxs hux hy hnys hyq
              · rw [hq] at hyq; exact (hIII s13 s22 (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩))).2 x' y' hx hnxs hux hy hnys hyq)
            (fun p x' y' hp hx hnxs hpx hy hnys hyw => by
              rcases hp with hp | hp
              · rw [hp] at hpx; exact (hIII s11 s23 (Or.inl ⟨rfl, Or.inr rfl⟩)).2 x' y' hx hnxs hpx hy hnys hyw
              · rw [hp] at hpx; exact (hIII s12 s23 (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))).2 x' y' hx hnxs hpx hy hnys hyw)
            x y hxU' hnxS hadj_ux hyU' hnyS hadj_yw hrx
      let Good : V n → Prop := fun z =>
        S1 z ∨ (U' z ∧ ¬ Sset z ∧ ∃ u, S1 u ∧ ∃ x, U' x ∧ ¬ Sset x ∧ G.adj u x ∧
          G.ReachIn (fun t => U' t ∧ ¬ Sset t) x z)
      have hGood_noT : ∀ z, Good z → ¬ T z := by
        rintro z (h1 | ⟨hU', _⟩)
        · have hA := hSset_A z ((hS_split z).mpr (Or.inl h1))
          rintro (rfl | rfl | rfl) <;> exact hA
        · exact hU'.2
      let R : V n → Prop := fun z => ¬ T z ∧ ¬ Good z
      have hPart : ∀ z, Good z ∨ R z ∨ T z := fun z => by
        by_cases hT : T z
        · exact Or.inr (Or.inr hT)
        · by_cases hG : Good z
          · exact Or.inl hG
          · exact Or.inr (Or.inl ⟨hT, hG⟩)
      have hDR : ∀ z, ¬ (Good z ∧ R z) := fun _ ⟨hG, _, hnG⟩ => hnG hG
      have hDT : ∀ z, ¬ (Good z ∧ T z) := fun z ⟨hG, hT⟩ => hGood_noT z hG hT
      have hRT : ∀ z, ¬ (R z ∧ T z) := fun _ ⟨⟨hnT, _⟩, hT⟩ => hnT hT
      have hNoEdge : ∀ a b, Good a → R b → ¬ G.adj a b := by
        intro a b ha hbR hadj
        have hbU : U b := fun hbv => hGood_noT a ha (hv_nbr_T a (G.adj_symm (hbv ▸ hadj)))
        have hbU' : U' b := ⟨hbU, hbR.1⟩
        rcases ha with ha1 | ⟨haU', hnaS, u, hu1, x, hxU', hnxS, hux, hr⟩
        · have hnSb : ¬ Sset b := fun hbS => hSset_nadj a b ((hS_split a).mpr (Or.inl ha1)) hbS hadj
          exact hbR.2 (Or.inr ⟨hbU', hnSb, a, ha1, b, hbU', hnSb, hadj, ReachIn.refl ⟨hbU', hnSb⟩⟩)
        · by_cases hbS : Sset b
          · rcases (hS_split b).mp hbS with hb1 | hb2
            · exact hbR.2 (Or.inl hb1)
            · exact hsingle_span u b hu1 hb2 x a hxU' hnxS hux haU' hnaS hadj hr
          · exact hbR.2 (Or.inr ⟨hbU', hbS, u, hu1, x, hxU', hnxS, hux, ReachIn.step hr ⟨hbU', hbS⟩ hadj⟩)
      have hD2 : 2 ≤ cardV n Good := by
        let D0 : V n → Prop := fun z => z = s11 ∨ z = s12
        have hD0_sub : ∀ z, D0 z → Good z := by
          rintro z (rfl | rfl)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr (Or.inl rfl))
        have hD0_card : cardV n D0 = 2 := by
          have hu := cardV_union_disjoint (P := fun z => z = s11) (Q := fun z => z = s12)
            (fun _ ⟨e1, e2⟩ => hs11_12 (e1.symm.trans e2))
          rw [cardV_singleton, cardV_singleton] at hu; exact hu
        have hle := cardV_mono hD0_sub
        omega
      have hR2 : 2 ≤ cardV n R := by
        have hv_noT : ¬ T v := by rintro (h | h | h) <;> exact absurd h Sum.inl_ne_inr
        have hv_noG : ¬ Good v := by
          rintro (h1 | ⟨⟨hU, _⟩, _⟩)
          · exact hv_nS v ((hS_split v).mpr (Or.inl h1)) rfl
          · exact hU rfl
        have hs21_noT : ¬ T s21 := fun hT => by
          have hA := hSset_A s21 (by simp [Sset, SL])
          rcases hT with h | h | h <;> rw [h] at hA <;> exact hA
        have hs21_noG : ¬ Good s21 := by
          rintro (h1 | ⟨_, hnS, _⟩)
          · rcases h1 with h | h | h
            · exact hne_idx 0 1 (by decide) h.symm
            · exact hne_idx 1 2 (by decide) h
            · exact hne_idx 1 4 (by decide) h
          · exact hnS (by simp [Sset, SL])
        let R0 : V n → Prop := fun z => z = v ∨ z = s21
        have hR0_sub : ∀ z, R0 z → R z := by
          rintro z (rfl | rfl)
          · exact ⟨hv_noT, hv_noG⟩
          · exact ⟨hs21_noT, hs21_noG⟩
        have hR0_card : cardV n R0 = 2 := by
          have hv21 : v ≠ s21 := fun h => hv_nS s21 (by simp [Sset, SL]) h.symm
          have hu := cardV_union_disjoint (P := fun z => z = v) (Q := fun z => z = s21)
            (fun _ ⟨e1, e2⟩ => hv21 (e1.symm.trans e2))
          rw [cardV_singleton, cardV_singleton] at hu; exact hu
        have hle := cardV_mono hR0_sub
        omega
      exact G.theorem_brace_three_cut_no_two_nonsingleton hb hn4 hT_card hPart hDR hDT hRT hNoEdge hD2 hR2

private theorem simpleCycle_of_flip (G : BipGraph n) (C : G.flip.SimpleCycle) :
    ∃ C_G : G.SimpleCycle, ∀ z : V n, z ∈ C_G.verts ↔ flipV z ∈ C.verts := by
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
  refine ⟨G.simpleCycleOfChain l hlen hnd hchain hwrap, fun v => ?_⟩
  change v ∈ C.verts.map flipV ↔ flipV v ∈ C.verts
  rw [List.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩; simpa using hw
  · intro hv; exact ⟨flipV v, hv, flipV_invol v⟩

/-- A degree-three vertex with a higher-degree neighbor has a cycle through its entire
neighborhood in its deletion. The fan proof uses only Lean core axioms. -/
theorem degree_three_neighbor_cycle_of_high_degree (G : BipGraph n) (hb : G.IsBrace)
    (hn4 : 4 ≤ n) {v w : V n} (hv : G.deg v = 3) (hadj : G.adj v w) (hw : 3 < G.deg w) :
    ∃ C : G.SimpleCycle, (∀ z ∈ C.verts, z ≠ v) ∧ ∀ y, G.adj v y → y ∈ C.verts := by
  apply Classical.byContradiction; intro hno
  have hterm := G.noncyclable_triple_terminals hb hn4 v (G.adj v)
    (fun _ hz e => G.adj_irrefl _ (e ▸ hz)) hv (fun C hC hN => hno ⟨C, hC, hN⟩) w hadj
  exact (Nat.ne_of_gt hw) hterm.2

private theorem obstruction_flip (G : BipGraph n) {v : V n} (h : G.HasDegreeThreeObstruction v) :
    G.flip.HasDegreeThreeObstruction (flipV v) := by
  rcases h with ⟨s,hs,hall⟩
  refine ⟨flipV s,fun e => hs (flipV_inj e),?_⟩
  intro y hy
  have hy' : G.adj v (flipV y) := by simpa using (G.adj_flip_iff (flipV v) y).mp hy
  have h' := hall _ hy'
  exact ⟨(G.deg_flip y).trans h'.1,(G.adj_flip_iff _ _).mpr (by simpa using h'.2)⟩

/-- In a brace on at least eight vertices, the absence of the local obstruction at a
degree-three vertex ensures that every triple of survivors lies on a cycle. -/
theorem three_cyclable_after_degree_three_of_no_obstruction (G : BipGraph n) (hb : G.IsBrace)
    (hn4 : 4 ≤ n) (v : V n) (hv : G.deg v = 3) (hgood : ¬ G.HasDegreeThreeObstruction v) :
    G.ThreeCyclableAfter v := by
  intro Q hQU hQcard
  cases v with
  | inl a0 => exact G.degree_three_deletion_cycle_A hb hn4 a0 hv hgood Q hQU hQcard
  | inr b0 =>
    let Q' : V n → Prop := fun x => Q (flipV x)
    have hQU' : ∀ x, Q' x → x ≠ .inl b0 := fun x hx e =>
      hQU (flipV x) hx (by simpa [flipV] using congrArg flipV e)
    have hQcard' : cardV n Q' = 3 := by rw [cardV_flip]; exact hQcard
    have hgood' : ¬ G.flip.HasDegreeThreeObstruction (.inl b0) :=
      fun h => hgood (G.flip.obstruction_flip h)
    rcases G.flip.degree_three_deletion_cycle_A (G.isBrace_flip hb) hn4 b0
        (by rw [G.deg_flip]; exact hv) hgood' Q' hQU' hQcard' with ⟨C,hCU,hQC⟩
    rcases G.simpleCycle_of_flip C with ⟨D,hmem⟩
    refine ⟨D,fun x hx e => ?_,fun x hx => ?_⟩
    · exact hCU _ ((hmem x).mp hx) (by subst e; rfl)
    · exact (hmem x).mpr (hQC _ (by simpa [Q'] using hx))

/-- Exact obstruction to three-vertex cyclability after deleting a degree-three vertex.
When it occurs, the three neighbors themselves give a failing triple. -/
theorem degree_three_deletion_not_three_cyclable_iff (G : BipGraph n) (hb : G.IsBrace)
    (hn4 : 4 ≤ n) (v : V n) (hv : G.deg v = 3) :
    ¬ G.ThreeCyclableAfter v ↔ G.HasDegreeThreeObstruction v := by
  constructor
  · intro hno
    exact Classical.byContradiction fun hgood =>
      hno (G.three_cyclable_after_degree_three_of_no_obstruction hb hn4 v hv hgood)
  · intro hbad hcycl
    rcases hcycl (G.adj v) (fun z hz e => G.adj_irrefl v (e ▸ hz)) hv with ⟨C,hvC,hN⟩
    exact G.degree_three_obstruction_forbids_neighbor_cycle hv hbad C hvC hN

/-- A specified survivor triple at a degree-three root fails precisely when it is the
root neighborhood and the three degree-three neighbors share a second neighbor. -/
theorem degree_three_triple_noncyclable_iff (G : BipGraph n) (hb : G.IsBrace) (hn4 : 4 ≤ n)
    (v : V n) (hv : G.deg v = 3) (Q : V n → Prop)
    (hQU : ∀ z, Q z → z ≠ v) (hQcard : cardV n Q = 3) :
    (∀ C : G.SimpleCycle, (∀ z ∈ C.verts, z ≠ v) → ¬ ∀ z, Q z → z ∈ C.verts) ↔
      (∀ z, Q z ↔ G.adj v z) ∧ G.HasDegreeThreeObstruction v := by
  constructor
  · intro hno
    refine ⟨G.degree_three_noncyclable_triple_eq_neighbors hb hn4 v hv Q hQU hQcard hno, ?_⟩
    apply (G.degree_three_deletion_not_three_cyclable_iff hb hn4 v hv).mp
    intro hcycl
    rcases hcycl Q hQU hQcard with ⟨C, hC, hQ⟩
    exact hno C hC hQ
  · rintro ⟨heq, hbad⟩ C hC hQ
    exact G.degree_three_obstruction_forbids_neighbor_cycle hv hbad C hC
      (fun z hz => hQ z ((heq z).mpr hz))

private theorem cubic_no_obstruction_A (G : BipGraph n) (hb : G.IsBrace)
    (hn4 : 4 ≤ n) (hreg : G.IsRegular 3) (a0 : Fin n) :
    ¬ G.HasDegreeThreeObstruction (.inl a0) := by
  rintro ⟨s,hs,hall⟩
  have hdeg : cardV n (G.adj (.inl a0)) = 3 := hreg _
  obtain ⟨a1,rfl⟩ : ∃ a, s = .inl a := by
    cases s with
    | inl a => exact ⟨a,rfl⟩
    | inr b =>
      obtain ⟨y,hy⟩ := cardV_pos_iff.mp (by omega : 0 < cardV n (G.adj (.inl a0)))
      cases y with
      | inl _ => exact False.elim hy
      | inr _ => exact False.elim (hall _ hy).2
  have hsub (y) (hy : G.adj (.inl a1) y) : G.adj (.inl a0) y := by
    apply Classical.byContradiction; intro hnot
    have hlt := cardV_strict_mono (P := G.adj (.inl a0)) (Q := G.adj (.inl a1))
      (fun y h => (hall y h).2) ⟨y,hnot,hy⟩
    change G.deg (.inl a0) < G.deg (.inl a1) at hlt
    rw [hreg _,hreg _] at hlt; omega
  let S : Fin n → Prop := fun a => a = a0 ∨ a = a1
  have hS : cardFin n S = 2 := by
    have h := cardFin_union_disjoint (P := fun a => a = a0) (Q := fun a => a = a1)
      (fun _ ⟨e₁,e₂⟩ => hs (congrArg Sum.inl (e₂.symm.trans e₁)))
    simpa [S,cardFin_singleton] using h
  have hexp := G.lemma_6_0_plummer_expansion (m := 2) (by decide) hb.1 (by omega)
    (by omega) (G.isBrace_two_extendable_of_n_ge_three hb (by omega)) S (by omega) (by omega)
  have hle : cardFin n (fun b => ∃ a, S a ∧ G.adjAB a b) ≤ G.degA a0 := by
    apply cardFin_mono
    rintro b ⟨a,rfl | rfl,ha⟩
    · exact ha
    · exact hsub (.inr b) ha
  have hd : G.degA a0 = 3 := (G.deg_inl a0).symm.trans (hreg _)
  omega

/-- **Cubic Brace Deletion Cyclability (`ζ(G - v) ≥ 3`, using ONLY `watkins_mesner_theorem_2`)**:
In every `3`-regular brace `G` on `2n ≥ 8` vertices, for any deleted vertex `v` and any `3`-element
subset `Q ⊆ V(G) \ {v}`, there exists a simple cycle in `G - v` containing all vertices of `Q`. -/
theorem theorem_cubic_brace_zeta_ge_three (G : BipGraph n)
    (hb : G.IsBrace) (hn4 : 4 ≤ n) (hreg : G.IsRegular 3)
    (v : V n) (Q : V n → Prop) (hQU : ∀ x, Q x → x ≠ v) (hQcard : cardV n Q = 3) :
    ∃ C : G.SimpleCycle, (∀ x ∈ C.verts, x ≠ v) ∧ ∀ x, Q x → x ∈ C.verts := by
  apply G.three_cyclable_after_degree_three_of_no_obstruction hb hn4 v (hreg v) _ Q hQU hQcard
  cases v with
  | inl a0 => exact G.cubic_no_obstruction_A hb hn4 hreg a0
  | inr b0 =>
    intro hbad
    exact G.flip.cubic_no_obstruction_A (G.isBrace_flip hb) hn4 (G.isRegular_flip hreg) b0
      (G.obstruction_flip hbad)

/-- Every brace on at least eight vertices with a degree-three vertex admits a simple
cycle that leaves a degree-three vertex isolated. Its surviving graph has no perfect matching. -/
theorem min_degree_three_brace_has_isolated_survivor (G : BipGraph n) (hb : G.IsBrace)
    (hn4 : 4 ≤ n) (h3 : ∃ v : V n, G.deg v = 3) :
    ∃ (v : V n) (C : G.SimpleCycle), G.deg v = 3 ∧ (∀ z ∈ C.verts, z ≠ v) ∧
      (∀ y, G.adj v y → y ∈ C.verts) ∧ ¬ G.HasPerfectMatchingOut (fun z => z ∉ C.verts) := by
  rcases h3 with ⟨v₀, hv₀⟩
  obtain ⟨v, C, hv, havoid, hN⟩ : ∃ (v : V n) (C : G.SimpleCycle), G.deg v = 3 ∧
      (∀ z ∈ C.verts, z ≠ v) ∧ ∀ y, G.adj v y → y ∈ C.verts := by
    by_cases hr : G.IsRegular 3
    · rcases G.theorem_cubic_brace_zeta_ge_three hb hn4 hr v₀ (G.adj v₀)
          (fun _ h e => G.adj_irrefl v₀ (e ▸ h)) hv₀ with ⟨C, ha, hN⟩
      exact ⟨v₀, C, hv₀, ha, hN⟩
    · have hmin := G.brace_minDeg_ge_three hb (by omega)
      obtain ⟨v, w, hv, hAdj, hw⟩ : ∃ v w, G.deg v = 3 ∧ G.adj v w ∧ 3 < G.deg w := by
        apply Classical.byContradiction; intro hnone
        apply hr; intro w
        have reach := hb.1.2 v₀ w trivial trivial
        induction reach with
        | refl _ => exact hv₀
        | @step x y _ _ hadj ih =>
          have hle : G.deg y ≤ 3 := by
            exact Classical.byContradiction fun h => hnone ⟨x, y, ih, hadj, by omega⟩
          exact Nat.le_antisymm hle (hmin y)
      rcases G.degree_three_neighbor_cycle_of_high_degree hb hn4 hv hAdj hw with ⟨C, ha, hN⟩
      exact ⟨v, C, hv, ha, hN⟩
  refine ⟨v, C, hv, havoid, hN, ?_⟩
  have hvout : v ∉ C.verts := fun h => havoid v h rfl
  rintro ⟨pm⟩
  cases v with
  | inl a =>
    rcases pm.adj a hvout with ⟨hout, hedge⟩
    exact hout (hN _ hedge)
  | inr b =>
    rcases pm.surj b hvout with ⟨a, ha, hm⟩
    have hedge := (pm.adj a ha).2
    rw [hm] at hedge
    exact ha (hN (.inl a) hedge)

/-- **Independent Resolution of the Cubic Case (`ℓ = 3`, using ONLY `watkins_mesner_theorem_2`)**:
The unique `3`-regular cycle-conformal brace is `K_{3,3}` (`n = 3`), matching Theorem 1.3 of
Gorsky & Kuske (`arXiv:2602.07331`). -/
theorem theorem_cubic_cycle_conformal_brace_eq_K33 (G : BipGraph n)
    (hb : G.IsBrace) (hreg : G.IsRegular 3) (hconf : G.IsCycleConformal) :
    G.IsCompleteBipartite ∧ n = 3 := by
  rcases hb.2 with ⟨rfl, _⟩ | ⟨hn3, _⟩
  · exfalso
    let v0 : V 2 := .inl ⟨0, by omega⟩
    have h3 : G.deg v0 = 3 := hreg v0
    have hle := G.deg_le_n v0
    omega
  · by_cases hn4 : 4 ≤ n
    · exfalso
      let v : V n := .inl ⟨0, by omega⟩
      let Q : V n → Prop := fun z => G.adj v z
      have hQU : ∀ z, Q z → z ≠ v := fun z hz he => by dsimp only [Q] at hz; exact G.adj_irrefl v (he ▸ hz)
      have hQcard : cardV n Q = 3 := by simpa [Q, deg] using hreg v
      rcases G.theorem_cubic_brace_zeta_ge_three hb hn4 hreg v Q hQU hQcard with ⟨C, hCU, hQC⟩
      exact G.lemma_6_2_neighborhood_non_cyclable hconf v C hCU hQC
    · have hne : n = 3 := by omega
      subst hne
      exact ⟨G.isCompleteBipartite_of_minDeg_eq (fun v => by rw [hreg v]; exact Nat.le_refl 3), rfl⟩

end CubicZetaAndFullResolution

section StrongConjectureFullResolution
variable {n : Nat}

/-- **Complete Resolution of the Strong Gorsky–Kuske Conjecture (`Conjecture 1.5`, `arXiv:2602.07331`)**:
Every cycle-conformal brace `G` on `2n ≥ 4` vertices (without any regularity assumption) is a
complete bipartite graph `K_{n,n}`.
Depends solely on standard Lean axioms plus `watkins_mesner_theorem_1` and `watkins_mesner_theorem_2`. -/
theorem theorem_strong_gorsky_kuske_full (G : BipGraph n)
    (hb : G.IsBrace) (hconf : G.IsCycleConformal) :
    G.IsCompleteBipartite := by
  rcases G.theorem_strong_gorsky_kuske_dichotomy hb hconf with hK | hreg3
  · exact hK
  · exact (G.theorem_cubic_cycle_conformal_brace_eq_K33 hb hreg3 hconf).1

/-- **Regular Gorsky–Kuske Conjecture 1.4 (`arXiv:2602.07331`)**

Every `ℓ`-regular cycle-conformal brace is `K_{ℓ,ℓ}`, with `n = ℓ`.
The proof uses the strong classification, which depends on standard Lean axioms and on
`watkins_mesner_theorem_1` for minimum degree at least four and
`watkins_mesner_theorem_2` for the cubic case. -/
theorem theorem_gorsky_kuske_all_regular (G : BipGraph n) {ℓ : Nat}
    (hb : G.IsBrace) (hreg : G.IsRegular ℓ) (hconf : G.IsCycleConformal) :
    G.IsCompleteBipartite ∧ n = ℓ := by
  have hK := G.theorem_strong_gorsky_kuske_full hb hconf
  exact ⟨hK, G.isCompleteBipartite_order_eq hb hreg hK⟩

end StrongConjectureFullResolution

end BipGraph
end GorskyKuske



