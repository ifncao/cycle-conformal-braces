/-
Copyright (c) 2026 Open Math Problems Contributors.
Main Theorem 6.5 & Corollaries 6.5a (ℓ = 4), 6.5b (ℓ = 5):
Using the single classical external axiom `watkins_mesner_theorem_1` (M. E. Watkins &
D. M. Mesner, Canad. J. Math. 19 (1967), 1319-1328, Theorem 1 for λ ≥ 3), proves that
for every ℓ ≥ 4, no ℓ-regular cycle-conformal brace G ≠ K_{ℓ,ℓ} can have κ(G) ∈ {ℓ - 1, ℓ}.
Unconditionally settles the Gorsky–Kuske Conjecture for ℓ = 4 and ℓ = 5.
-/
import GorskyKuske.ParitySwap

namespace GorskyKuske

open Classical

/-- **Classical External Axiom — Watkins–Mesner (1967, Theorem 1)**:
In any finite simple graph `H = G[U]` with vertex connectivity `λ ≥ 3`, if some subset
`Q ⊆ U` of size `|Q| = λ + 1` lies on no simple cycle of `H`, then there exists a
`λ`-vertex-cut `S ⊆ U` of `H` separating `H - S` into at least `λ + 1` connected components.

Note: By Watkins & Mesner (*Canad. J. Math.* 19, 1967, pp. 1319–1328), Theorem 1 has zero
exceptional Types I–III for any `λ ≥ 3` (Types II–III occur strictly at `λ = 2` in Theorem 2). -/
axiom watkins_mesner_theorem_1 {n : Nat} (G : BipGraph n) (U : V n → Prop) (lam : Nat) :
  3 ≤ lam →
  G.HasConnectivityIn U lam →
  (∃ Q : V n → Prop, (∀ x, Q x → U x) ∧ cardV n Q = lam + 1 ∧
    ∀ C : G.SimpleCycle, (∀ x ∈ C.verts, U x) → ¬ ∀ x, Q x → x ∈ C.verts) →
  ∃ (S : V n → Prop) (r : Nat) (_cd : G.ComponentDecomp U S r),
    (∀ x, S x → U x) ∧ cardV n S = lam ∧ lam + 1 ≤ r

namespace BipGraph

section MainTheoremHelpers
variable {n : Nat}

/-- Count neighbors of `w` across `r ≥ ℓ` disjoint sets `Ds i` in an `ℓ`-regular graph:
if `w` touches every `Ds i`, then `r = ℓ`, each `Ds i` gets exact `1` neighbor of `w`,
and all neighbors of `w` lie in `⋃ i, Ds i`. -/
theorem regular_touch_all_exact_one (G : BipGraph n) {ℓ r : Nat}
    (hreg : G.IsRegular ℓ) (hr_ge : ℓ ≤ r)
    (Ds : Fin r → V n → Prop)
    (hD_disj : ∀ i j : Fin r, i ≠ j → ∀ x, Ds i x → ¬ Ds j x)
    {w : V n} (htouch : ∀ i : Fin r, ∃ u, Ds i u ∧ G.adj w u) :
    r = ℓ ∧
    (∀ i : Fin r, cardV n (fun u => Ds i u ∧ G.adj w u) = 1) ∧
    (∀ u, G.adj w u → ∃ i : Fin r, Ds i u) := by
  let f : Fin r → Nat := fun i => cardV n (fun u => Ds i u ∧ G.adj w u)
  have hf_pos : ∀ i : Fin r, 1 ≤ f i := by
    intro i
    rcases htouch i with ⟨u, huD, hadj⟩
    exact cardV_pos_iff.mpr ⟨u, huD, hadj⟩
  have hsum_eq : finSum r f = cardV n (fun u => G.adj w u ∧ ∃ i : Fin r, Ds i u) := by
    have hf_eq : finSum r f = finSum r (fun i => cardV n (fun u => G.adj w u ∧ Ds i u)) :=
      finSum_congr (fun i => cardV_congr (fun u => And.comm))
    rw [hf_eq]
    exact listCard_double_count_sum_eq (n := n) Ds
      (fun x i j hi hj => Classical.byContradiction fun hne => hD_disj i j hne x hi hj)
      (fun u => G.adj w u)
  have hsum_le : finSum r f ≤ ℓ := by
    rw [hsum_eq]
    have hm : cardV n (fun u => G.adj w u ∧ ∃ i : Fin r, Ds i u) ≤ cardV n (fun u => G.adj w u) :=
      cardV_mono (fun _ h => h.1)
    have hd : cardV n (fun u => G.adj w u) = ℓ := hreg w
    omega
  have hpig := finSum_pigeonhole_ge (r := r) hf_pos
  have hr_eq : r = ℓ := by omega
  have hsum_exact : finSum r f = r * 1 := by omega
  have hf_one : ∀ i : Fin r, f i = 1 :=
    finSum_pigeonhole_eq_iff (r := r) hf_pos hsum_exact
  have hall : ∀ u, G.adj w u → ∃ i : Fin r, Ds i u := by
    intro u hadj
    exact Classical.byContradiction fun hno => by
      have hstrict : cardV n (fun x => G.adj w x ∧ ∃ i : Fin r, Ds i x) < cardV n (fun x => G.adj w x) :=
        cardV_strict_mono (fun _ h => h.1) ⟨u, fun h => hno h.2, hadj⟩
      have hd : cardV n (fun x => G.adj w x) = ℓ := hreg w
      omega
  exact ⟨hr_eq, hf_one, hall⟩

/-- Component edge-balance equation on `A`-side for `(U, S)` with `U = True` or `U = (· ≠ .inl v₀)`.
Notice `B`-vertices in `U` are ALL `B`-vertices! -/
theorem component_edge_eq_A (G : BipGraph n) {ℓ r : Nat} (hreg : G.IsRegular ℓ)
    {U S : V n → Prop} (hUB : ∀ b : Fin n, U (.inr b))
    (cd : G.ComponentDecomp U S r) (j : Fin r)
    (hS_one : ∀ b : Fin n, S (.inr b) → cardFin n (fun a => cd.CompPiece j (.inl a) ∧ G.adjAB a b) = 1) :
    cardFin n (fun a => cd.CompPiece j (.inl a)) * ℓ =
      G.edgeCountAB (fun a => cd.CompPiece j (.inl a)) (fun b => cd.CompPiece j (.inr b)) +
      cardFin n (fun b => S (.inr b)) := by
  let DA := fun a => cd.CompPiece j (.inl a)
  let DB := fun b => cd.CompPiece j (.inr b)
  let SB := fun b => S (.inr b)
  have hL : G.edgeCountAB DA (fun _ => True) = cardFin n DA * ℓ :=
    G.edgeCountAB_left_all DA (fun a _ => by simpa [deg_inl] using hreg (.inl a))
  have hsplit := G.edgeCountAB_split_right DA (fun _ => True) (fun b => DB b ∨ SB b)
  have hzero : G.edgeCountAB DA (fun b => True ∧ ¬ (DB b ∨ SB b)) = 0 := by
    rw [edgeCountAB_eq_zero_iff]
    intro a b ha ⟨_, hnot⟩ hadj
    rcases cd.piece_closed j ha (hUB b) ((G.adj_inl_inr a b).mpr hadj) with hS | hD
    · exact hnot (Or.inr hS)
    · exact hnot (Or.inl hD)
  have hdisj : ∀ b, ¬ (DB b ∧ SB b) := fun b ⟨hbD, hbS⟩ => (G.compOf_subset hbD).2 hbS
  have hcongr : G.edgeCountAB DA (fun b => True ∧ (DB b ∨ SB b)) =
      G.edgeCountAB DA DB + G.edgeCountAB DA SB := by
    rw [← G.edgeCountAB_add_right DA DB SB hdisj]
    exact G.edgeCountAB_congr (fun _ => Iff.rfl) (fun b => by simp)
  have hSB_eq : G.edgeCountAB DA SB = cardFin n SB := by
    rw [edgeCountAB_symm]
    have hsum : listSum (List.finRange n) (fun b => cardFin n (fun a => DA a ∧ SB b ∧ G.adjAB a b)) =
        listCard (List.finRange n) SB := by
      have hind : ∀ l : List (Fin n),
          listSum l (fun b => cardFin n (fun a => DA a ∧ SB b ∧ G.adjAB a b)) =
            listCard l SB := by
        intro l
        induction l with
        | nil => rfl
        | cons b bs ih =>
          rw [listSum_cons, listCard_cons, ih]
          by_cases hb : SB b
          · have hc : cardFin n (fun a => DA a ∧ SB b ∧ G.adjAB a b) =
                cardFin n (fun a => DA a ∧ G.adjAB a b) :=
              cardFin_congr (fun a => by simp [hb])
            rw [hc, hS_one b hb]; simp [hb]
          · have hc : cardFin n (fun a => DA a ∧ SB b ∧ G.adjAB a b) = 0 :=
              cardFin_eq_zero_iff.mpr (fun a h => hb h.2.1)
            rw [hc]; simp [hb]
      exact hind (List.finRange n)
    exact hsum
  dsimp only [DA, DB, SB] at *
  omega

/-- Component edge-balance equation on `B`-side when `U = True` (`v₀` not deleted). -/
theorem component_edge_eq_B_full (G : BipGraph n) {ℓ r : Nat} (hreg : G.IsRegular ℓ)
    {W : V n → Prop} (cd : G.ComponentDecomp (fun _ => True) W r) (j : Fin r)
    (hW_one : ∀ a : Fin n, W (.inl a) → cardFin n (fun b => cd.CompPiece j (.inr b) ∧ G.adjAB a b) = 1) :
    cardFin n (fun b => cd.CompPiece j (.inr b)) * ℓ =
      G.edgeCountAB (fun a => cd.CompPiece j (.inl a)) (fun b => cd.CompPiece j (.inr b)) +
      cardFin n (fun a => W (.inl a)) := by
  let DA := fun a => cd.CompPiece j (.inl a)
  let DB := fun b => cd.CompPiece j (.inr b)
  let WA := fun a => W (.inl a)
  have hR : G.edgeCountAB (fun _ => True) DB = cardFin n DB * ℓ :=
    G.edgeCountAB_right_all DB (fun b _ => by simpa [deg_inr] using hreg (.inr b))
  have hsplit := G.edgeCountAB_split_left (fun _ => True) (fun a => DA a ∨ WA a) DB
  have hzero : G.edgeCountAB (fun a => True ∧ ¬ (DA a ∨ WA a)) DB = 0 := by
    rw [edgeCountAB_eq_zero_iff]
    intro a b ⟨_, hnot⟩ hb hadj
    rcases cd.piece_closed j hb trivial ((G.adj_inr_inl b a).mpr hadj) with hW | hD
    · exact hnot (Or.inr hW)
    · exact hnot (Or.inl hD)
  have hdisj : ∀ a, ¬ (DA a ∧ WA a) := fun a ⟨haD, haW⟩ => (G.compOf_subset haD).2 haW
  have hcongr : G.edgeCountAB (fun a => True ∧ (DA a ∨ WA a)) DB =
      G.edgeCountAB DA DB + G.edgeCountAB WA DB := by
    rw [← G.edgeCountAB_add_left DA WA DB hdisj]
    exact G.edgeCountAB_congr (fun a => by simp) (fun _ => Iff.rfl)
  have hWA_eq : G.edgeCountAB WA DB = cardFin n WA := by
    unfold edgeCountAB
    have hind : ∀ l : List (Fin n),
        listSum l (fun a => cardFin n (fun b => WA a ∧ DB b ∧ G.adjAB a b)) =
          listCard l WA := by
      intro l
      induction l with
      | nil => rfl
      | cons a as ih =>
        rw [listSum_cons, listCard_cons, ih]
        by_cases ha : WA a
        · have hc : cardFin n (fun b => WA a ∧ DB b ∧ G.adjAB a b) =
              cardFin n (fun b => DB b ∧ G.adjAB a b) :=
            cardFin_congr (fun b => by simp [ha])
          rw [hc, hW_one a ha]; simp [ha]
        · have hc : cardFin n (fun b => WA a ∧ DB b ∧ G.adjAB a b) = 0 :=
            cardFin_eq_zero_iff.mpr (fun b h => ha h.1)
          rw [hc]; simp [ha]
    exact hind (List.finRange n)
  dsimp only [DA, DB, WA] at *
  omega

/-- Component edge-balance equation on `B`-side when `v = .inl v₀` is deleted (`U = (· ≠ .inl v₀)`). -/
theorem component_edge_eq_B_delA (G : BipGraph n) {ℓ r : Nat} (hreg : G.IsRegular ℓ)
    (v₀ : Fin n) {S : V n → Prop} (hSv₀ : ¬ S (.inl v₀))
    (cd : G.ComponentDecomp (fun x => x ≠ .inl v₀) S r) (j : Fin r)
    (hS_one : ∀ a : Fin n, S (.inl a) → cardFin n (fun b => cd.CompPiece j (.inr b) ∧ G.adjAB a b) = 1) :
    cardFin n (fun b => cd.CompPiece j (.inr b)) * ℓ =
      G.edgeCountAB (fun a => cd.CompPiece j (.inl a)) (fun b => cd.CompPiece j (.inr b)) +
      cardFin n (fun a => S (.inl a)) +
      cardFin n (fun b => cd.CompPiece j (.inr b) ∧ G.adjAB v₀ b) := by
  let DA := fun a => cd.CompPiece j (.inl a)
  let DB := fun b => cd.CompPiece j (.inr b)
  let SA := fun a => S (.inl a)
  have hR : G.edgeCountAB (fun _ => True) DB = cardFin n DB * ℓ :=
    G.edgeCountAB_right_all DB (fun b _ => by simpa [deg_inr] using hreg (.inr b))
  have hsplit := G.edgeCountAB_split_left (fun _ => True) (fun a => DA a ∨ SA a ∨ a = v₀) DB
  have hzero : G.edgeCountAB (fun a => True ∧ ¬ (DA a ∨ SA a ∨ a = v₀)) DB = 0 := by
    rw [edgeCountAB_eq_zero_iff]
    intro a b ⟨_, hnot⟩ hb hadj
    have hne : (.inl a : V n) ≠ .inl v₀ := fun h => hnot (Or.inr (Or.inr (Sum.inl.inj h)))
    rcases cd.piece_closed j hb hne ((G.adj_inr_inl b a).mpr hadj) with hS | hD
    · exact hnot (Or.inr (Or.inl hS))
    · exact hnot (Or.inl hD)
  have hdisj1 : ∀ a, ¬ (DA a ∧ (SA a ∨ a = v₀)) := by
    rintro a ⟨haD, haS | rfl⟩
    · exact (G.compOf_subset haD).2 haS
    · exact (G.compOf_subset haD).1 rfl
  have hdisj2 : ∀ a, ¬ (SA a ∧ a = v₀) := by
    rintro a ⟨haS, rfl⟩
    exact hSv₀ haS
  have hcongr : G.edgeCountAB (fun a => True ∧ (DA a ∨ SA a ∨ a = v₀)) DB =
      G.edgeCountAB DA DB + G.edgeCountAB SA DB + G.edgeCountAB (fun a => a = v₀) DB := by
    rw [Nat.add_assoc]
    rw [← G.edgeCountAB_add_left SA (fun a => a = v₀) DB hdisj2]
    rw [← G.edgeCountAB_add_left DA (fun a => SA a ∨ a = v₀) DB hdisj1]
    exact G.edgeCountAB_congr (fun a => by simp) (fun _ => Iff.rfl)
  have hSA_eq : G.edgeCountAB SA DB = cardFin n SA := by
    unfold edgeCountAB
    have hind : ∀ l : List (Fin n),
        listSum l (fun a => cardFin n (fun b => SA a ∧ DB b ∧ G.adjAB a b)) =
          listCard l SA := by
      intro l
      induction l with
      | nil => rfl
      | cons a as ih =>
        rw [listSum_cons, listCard_cons, ih]
        by_cases ha : SA a
        · have hc : cardFin n (fun b => SA a ∧ DB b ∧ G.adjAB a b) =
              cardFin n (fun b => DB b ∧ G.adjAB a b) :=
            cardFin_congr (fun b => by simp [ha])
          rw [hc, hS_one a ha]; simp [ha]
        · have hc : cardFin n (fun b => SA a ∧ DB b ∧ G.adjAB a b) = 0 :=
            cardFin_eq_zero_iff.mpr (fun b h => ha h.1)
          rw [hc]; simp [ha]
    exact hind (List.finRange n)
  have hv₀_eq : G.edgeCountAB (fun a => a = v₀) DB =
      cardFin n (fun b => DB b ∧ G.adjAB v₀ b) :=
    G.edgeCountAB_singleton_left v₀ DB
  dsimp only [DA, DB, SA] at *
  omega

/-- Shared elimination of the all-`(b_j = a_j + 1)` configuration (`W ⊆ A`, `|W| = ℓ`) via
Plummer's `+2` brace expansion (`Lemma 6.0`). -/
theorem contradict_all_plus_one_of_brace (G : BipGraph n) {ℓ r : Nat}
    (hb : G.IsBrace) (hℓ : 4 ≤ ℓ) (hreg : G.IsRegular ℓ) (hnotK : ¬ G.IsCompleteBipartite)
    {W : V n → Prop} (hWA_only : ∀ b : Fin n, ¬ W (.inr b))
    (hW_card : cardFin n (fun a => W (.inl a)) = ℓ)
    (cd : G.ComponentDecomp (fun _ => True) W r)
    (hplus1 : ∀ j : Fin r,
      cardFin n (fun b => cd.CompPiece j (.inr b)) =
        cardFin n (fun a => cd.CompPiece j (.inl a)) + 1) : False := by
  have hn : ℓ + 1 ≤ n := G.exists_n_ge_deg_plus_one hreg hnotK
  have hext2 : G.IsMExtendable 2 := G.isBrace_two_extendable_of_n_ge_three hb (by omega)
  have hpartA := G.cut_partition_card_A cd
  have hsum_pos : 0 < finSum r (fun j => cardFin n (fun a => cd.CompPiece j (.inl a))) := by
    omega
  rcases finSum_exists_pos hsum_pos with ⟨j₀, hj₀_pos⟩
  let a₀ := cardFin n (fun a => cd.CompPiece j₀ (.inl a))
  have ha₀_le_sum : a₀ ≤ finSum r (fun j => cardFin n (fun a => cd.CompPiece j (.inl a))) :=
    finSum_ge_of_elem (fun j => cardFin n (fun a => cd.CompPiece j (.inl a))) j₀
  have hexp := G.lemma_6_0_plummer_expansion (m := 2) (by omega) hb.1 (by omega) (by omega) hext2
    (fun a => cd.CompPiece j₀ (.inl a)) hj₀_pos (by dsimp only [a₀] at *; omega)
  have hNB_le : cardFin n (fun b => ∃ a, cd.CompPiece j₀ (.inl a) ∧ G.adjAB a b) ≤
      cardFin n (fun b => cd.CompPiece j₀ (.inr b)) := by
    apply cardFin_mono
    rintro b ⟨a, ha, hadj⟩
    rcases cd.piece_closed j₀ ha trivial ((G.adj_inl_inr a b).mpr hadj) with hW | hD
    · exact False.elim (hWA_only b hW)
    · exact hD
  have hp := hplus1 j₀
  dsimp only [a₀] at *
  omega

/-- Lift a `ComponentDecomp (· ≠ v) S r` into `ComponentDecomp (fun _ => True) (fun x => S x ∨ x = v) r`. -/
def componentDecomp_of_del_vertex (G : BipGraph n) (v : V n) {S : V n → Prop} {r : Nat}
    (cd : G.ComponentDecomp (fun x => x ≠ v) S r) :
    G.ComponentDecomp (fun _ => True) (fun x => S x ∨ x = v) r where
  reps := cd.reps
  mem i := ⟨trivial, fun h => h.elim (cd.mem i).2 (cd.mem i).1⟩
  disjoint i j hij := by
    apply cd.disjoint i j
    exact G.reachIn_mono (fun z ⟨_, hnz⟩ => ⟨fun h => hnz (Or.inr h), fun h => hnz (Or.inl h)⟩) hij
  cover y hy := by
    have hyv : y ≠ v := fun h => hy.2 (Or.inr h)
    have hynS : ¬ S y := fun h => hy.2 (Or.inl h)
    rcases cd.cover y ⟨hyv, hynS⟩ with ⟨i, hi⟩
    exact ⟨i, G.reachIn_mono (fun z ⟨hzv, hznS⟩ => ⟨trivial, fun h => h.elim hznS hzv⟩) hi⟩

theorem compPiece_of_del_vertex (G : BipGraph n) (v : V n) {S : V n → Prop} {r : Nat}
    (cd : G.ComponentDecomp (fun x => x ≠ v) S r) (i : Fin r) (z : V n) :
    (G.componentDecomp_of_del_vertex v cd).CompPiece i z ↔ cd.CompPiece i z := by
  constructor
  · intro h
    exact G.reachIn_mono (fun w ⟨_, hnw⟩ => ⟨fun heq => hnw (Or.inr heq), fun hs => hnw (Or.inl hs)⟩) h
  · intro h
    exact G.reachIn_mono (fun w ⟨hwv, hwnS⟩ => ⟨trivial, fun h' => h'.elim hwnS hwv⟩) h

end MainTheoremHelpers

section MainCases
variable {n : Nat}

/-- **Case 1** (`κ(G) = ℓ`): Eliminates all non-`K_{ℓ,ℓ}` `ℓ`-regular cycle-conformal braces with `κ(G) = ℓ` (`ℓ ≥ 4`). -/
theorem case1_kappa_eq_deg (G : BipGraph n) {ℓ : Nat}
    (hb : G.IsBrace) (hℓ : 4 ≤ ℓ) (hreg : G.IsRegular ℓ)
    (hconf : G.IsCycleConformal) (hκ : G.HasConnectivity ℓ)
    (hnotK : ¬ G.IsCompleteBipartite) : False := by
  have hn : ℓ + 1 ≤ n := G.exists_n_ge_deg_plus_one hreg hnotK
  let v₀ : Fin n := ⟨0, by omega⟩
  let v : V n := .inl v₀
  let U : V n → Prop := fun x => x ≠ v
  have hκH := G.hasConnectivityIn_del_vertex_of_deg hreg (by omega) hn hκ v
  have hno_cyc : ∃ Q : V n → Prop, (∀ x, Q x → U x) ∧ cardV n Q = (ℓ - 1) + 1 ∧
      ∀ C : G.SimpleCycle, (∀ x ∈ C.verts, U x) → ¬ ∀ x, Q x → x ∈ C.verts := by
    refine ⟨fun x => G.adj v x, fun x hx => fun heq => G.adj_irrefl v (heq ▸ hx), ?_, ?_⟩
    · have := hreg v; unfold deg at this; omega
    · intro C hCU
      exact G.lemma_6_2_neighborhood_non_cyclable hconf v C hCU
  rcases watkins_mesner_theorem_1 G U (ℓ - 1) (by omega) hκH hno_cyc with
    ⟨S, r, cd, hSU, hScard, hr_ge⟩
  let W : V n → Prop := fun x => S x ∨ x = v
  let cdW := G.componentDecomp_of_del_vertex v cd
  have hnvS : ¬ S v := fun h => hSU v h rfl
  have hW_card : cardV n W = ℓ := by
    have hdisj : ∀ x, ¬ (S x ∧ x = v) := fun x ⟨h1, h2⟩ => hnvS (h2 ▸ h1)
    have hu := cardV_union_disjoint hdisj
    have h1 := cardV_singleton v
    change cardV n W = cardV n S + cardV n (fun x => x = v) at hu
    omega
  have hr2 : 2 ≤ r := by omega
  have htouch : ∀ w, W w → ∀ i : Fin r, ∃ u, cdW.CompPiece i u ∧ G.adj w u :=
    G.min_cut_touches_every_component hκ cdW hW_card hr2
  -- Pick `v` (or any w ∈ W) to force r = ℓ and exact 1 neighbor per component
  have hr_eq : r = ℓ :=
    (G.regular_touch_all_exact_one hreg (by omega) cdW.CompPiece
      (fun i j hij x hi hj => hij (cdW.piece_disjoint hi hj))
      (htouch v (Or.inr rfl))).1
  have hW_exact : ∀ w, W w → ∀ i : Fin r, cardV n (fun u => cdW.CompPiece i u ∧ G.adj w u) = 1 :=
    fun w hw => (G.regular_touch_all_exact_one hreg (by omega) cdW.CompPiece
      (fun i j hij x hi hj => hij (cdW.piece_disjoint hi hj))
      (htouch w hw)).2.1
  have hW_one_A : ∀ j : Fin r, ∀ a : Fin n, W (.inl a) →
      cardFin n (fun b => cdW.CompPiece j (.inr b) ∧ G.adjAB a b) = 1 := by
    intro j a haW
    have hc := hW_exact (.inl a) haW j
    rw [cardV_eq_add] at hc
    have h0 : cardFin n (fun a' => cdW.CompPiece j (.inl a') ∧ G.adj (.inl a) (.inl a')) = 0 :=
      cardFin_eq_zero_iff.mpr (fun a' h => h.2)
    rw [h0, Nat.zero_add] at hc
    exact hc
  have hW_one_B : ∀ j : Fin r, ∀ b : Fin n, W (.inr b) →
      cardFin n (fun a => cdW.CompPiece j (.inl a) ∧ G.adjAB a b) = 1 := by
    intro j b hbW
    have hc := hW_exact (.inr b) hbW j
    rw [cardV_eq_add] at hc
    have h0 : cardFin n (fun b' => cdW.CompPiece j (.inr b') ∧ G.adj (.inr b) (.inr b')) = 0 :=
      cardFin_eq_zero_iff.mpr (fun b' h => h.2)
    rw [h0, Nat.add_zero] at hc
    exact hc
  let wA := cardFin n (fun a => W (.inl a))
  let wB := cardFin n (fun b => W (.inr b))
  have hw_sum : wA + wB = ℓ := by
    have := cardV_eq_add W; dsimp only [wA, wB]; omega
  have hwA_pos : 1 ≤ wA := cardFin_pos_iff.mpr ⟨v₀, Or.inr rfl⟩
  have hedge_eq : ∀ j : Fin r,
      cardFin n (fun a => cdW.CompPiece j (.inl a)) * ℓ + wA =
      cardFin n (fun b => cdW.CompPiece j (.inr b)) * ℓ + wB := by
    intro j
    have hA := G.component_edge_eq_A hreg (fun _ => trivial) cdW j (hW_one_B j)
    have hB := G.component_edge_eq_B_full hreg cdW j (hW_one_A j)
    dsimp only [wA, wB, W] at *
    omega
  by_cases hwB0 : wB = 0
  · have hWA_only : ∀ b : Fin n, ¬ W (.inr b) := fun b hb => by
      have hpos : 0 < wB := cardFin_pos_iff.mpr ⟨b, hb⟩
      omega
    have hplus1 : ∀ j : Fin r,
        cardFin n (fun b => cdW.CompPiece j (.inr b)) =
          cardFin n (fun a => cdW.CompPiece j (.inl a)) + 1 := by
      intro j
      have heq := hedge_eq j
      rw [hwB0, Nat.add_zero] at heq
      have hwA_eq : wA = ℓ := by omega
      rw [hwA_eq] at heq
      have hmul : (cardFin n (fun a => cdW.CompPiece j (.inl a)) + 1) * ℓ =
          cardFin n (fun b => cdW.CompPiece j (.inr b)) * ℓ := by
        rw [Nat.add_mul, Nat.one_mul]; exact heq
      exact (Nat.eq_of_mul_eq_mul_right (by omega : 0 < ℓ) hmul).symm
    have hWA_eq_len : cardFin n (fun a => W (.inl a)) = ℓ := by
      dsimp only [wA] at hw_sum; omega
    exact G.contradict_all_plus_one_of_brace hb hℓ hreg hnotK hWA_only hWA_eq_len cdW hplus1
  · have hwB_pos : 1 ≤ wB := by omega
    have hbal_eq : wA = wB ∧
        ∀ j : Fin r, cardFin n (fun a => cdW.CompPiece j (.inl a)) =
          cardFin n (fun b => cdW.CompPiece j (.inr b)) := by
      let j0 : Fin r := ⟨0, by omega⟩
      have heq0 := hedge_eq j0
      have hdiff0 : cardFin n (fun a => cdW.CompPiece j0 (.inl a)) =
          cardFin n (fun b => cdW.CompPiece j0 (.inr b)) := by
        by_cases hlt : cardFin n (fun a => cdW.CompPiece j0 (.inl a)) <
            cardFin n (fun b => cdW.CompPiece j0 (.inr b))
        · have hm : (cardFin n (fun a => cdW.CompPiece j0 (.inl a)) + 1) * ℓ ≤
              cardFin n (fun b => cdW.CompPiece j0 (.inr b)) * ℓ :=
            Nat.mul_le_mul_right ℓ hlt
          rw [Nat.add_mul, Nat.one_mul] at hm
          omega
        · by_cases hgt : cardFin n (fun b => cdW.CompPiece j0 (.inr b)) <
              cardFin n (fun a => cdW.CompPiece j0 (.inl a))
          · have hm : (cardFin n (fun b => cdW.CompPiece j0 (.inr b)) + 1) * ℓ ≤
                cardFin n (fun a => cdW.CompPiece j0 (.inl a)) * ℓ :=
              Nat.mul_le_mul_right ℓ hgt
            rw [Nat.add_mul, Nat.one_mul] at hm
            omega
          · omega
      have hw_eq : wA = wB := by rw [hdiff0] at heq0; omega
      refine ⟨hw_eq, ?_⟩
      intro j
      have heqj := hedge_eq j
      rw [hw_eq] at heqj
      have hmul : cardFin n (fun a => cdW.CompPiece j (.inl a)) * ℓ =
          cardFin n (fun b => cdW.CompPiece j (.inr b)) * ℓ := by omega
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < ℓ) hmul
    have hwA2 : 2 ≤ wA := by omega
    have hwB2 : 2 ≤ wB := by omega
    let Ds : Fin (cardV n W) → V n → Prop := fun i => cdW.CompPiece ⟨i.1, by omega⟩
    exact G.parity_swap_no_full_two_two hconf W hwA2 hwB2 Ds
      (fun i => cdW.piece_connected _)
      (fun i j hij x hi hj => by
        have h := cdW.piece_disjoint hi hj
        have hv : i.1 = j.1 := congrArg (@Fin.val r) h
        exact hij (Fin.ext hv))
      (fun i x hxW hxD => (G.compOf_subset hxD).2 hxW)
      (fun i w hw => htouch w hw _)
      (fun x y hx hadj => by
        rcases cdW.piece_closed ⟨0, by rw [hW_card] at *; omega⟩ hx trivial hadj with hW | hD
        · exact Or.inr hW
        · exact Or.inl hD)

private theorem finSum_ge_add_of_ne : {r : Nat} → (f : Fin r → Nat) → {i j : Fin r} → i ≠ j →
    f i + f j ≤ finSum r f
  | 0, _, i, _, _ => Fin.elim0 i
  | r + 1, f, i, j, hij => by
    refine Fin.cases (motive := fun x => x ≠ j → f x + f j ≤ finSum (r + 1) f) ?_ ?_ i hij
    · intro h0j
      refine Fin.cases (motive := fun y => (0 : Fin (r + 1)) ≠ y → f 0 + f y ≤ finSum (r + 1) f) ?_ ?_ j h0j
      · intro h0; exact False.elim (h0 rfl)
      · intro k _
        have hle := finSum_ge_of_elem (fun m => f m.succ) k
        simp only [finSum_succ]; omega
    · intro k hkj
      refine Fin.cases (motive := fun y => k.succ ≠ y → f k.succ + f y ≤ finSum (r + 1) f) ?_ ?_ j hkj
      · intro _
        have hle := finSum_ge_of_elem (fun m => f m.succ) k
        simp only [finSum_succ]; omega
      · intro m hkm
        have hne : k ≠ m := fun h => hkm (congrArg Fin.succ h)
        have hle := finSum_ge_add_of_ne (fun p => f p.succ) hne
        simp only [finSum_succ]; omega

/-- **Case 2** (`κ(G) = ℓ - 1`, `ℓ ≥ 5`): Eliminates all non-`K_{ℓ,ℓ}` `ℓ`-regular cycle-conformal
braces with `κ(G) = ℓ - 1` via atom deletion (`Theorem 6.3`), Watkins–Mesner (`Theorem 1`),
and exhaustive `(s_A, s_B, d_j)` balance splits (`Lemma 6.0` & `Lemma 6.4`). -/
theorem case2_kappa_eq_deg_sub_one (G : BipGraph n) {ℓ : Nat}
    (hb : G.IsBrace) (hℓ : 5 ≤ ℓ) (hreg : G.IsRegular ℓ)
    (hconf : G.IsCycleConformal) (hκ : G.HasConnectivity (ℓ - 1))
    (hnotK : ¬ G.IsCompleteBipartite) : False := by
  have hn : ℓ + 1 ≤ n := G.exists_n_ge_deg_plus_one hreg hnotK
  rcases G.exists_atom hκ with ⟨C1, T, hatom⟩
  have hv₀_ex : ∃ v₀ : Fin n, C1 (.inl v₀) := by
    rcases hatom with ⟨_, hTcard, ⟨rT, cdT, iT, hC1_eq⟩, _⟩
    rcases (G.theorem_6_3_component_size_ge hreg (Nat.le_of_eq hTcard) (by omega) cdT iT).2.2.1 with ⟨v₀, hv₀⟩
    exact ⟨v₀, hC1_eq ▸ hv₀⟩
  rcases hv₀_ex with ⟨v₀, hv₀C1⟩
  let v : V n := .inl v₀
  let U : V n → Prop := fun x => x ≠ v
  have hκH := G.theorem_6_3_atom_deletion_connectivity hreg hκ (by omega) (by omega) hatom hv₀C1
  have hno_cyc : ∃ Q : V n → Prop, (∀ x, Q x → U x) ∧ cardV n Q = (ℓ - 1) + 1 ∧
      ∀ C : G.SimpleCycle, (∀ x ∈ C.verts, U x) → ¬ ∀ x, Q x → x ∈ C.verts := by
    refine ⟨fun x => G.adj v x, fun x hx heq => G.adj_irrefl v (heq ▸ hx), ?_, ?_⟩
    · have := hreg v; unfold deg at this; omega
    · intro C hCU
      exact G.lemma_6_2_neighborhood_non_cyclable hconf v C hCU
  rcases watkins_mesner_theorem_1 G U (ℓ - 1) (by omega) hκH hno_cyc with
    ⟨S, r, cd, hSU, hScard, hr_ge⟩
  have hSv₀ : ¬ S v := fun h => hSU v h rfl
  have hr2 : 2 ≤ r := by omega
  have htouch : ∀ s, S s → ∀ i : Fin r, ∃ u, cd.CompPiece i u ∧ G.adj s u :=
    G.min_cut_touches_every_component hκH cd hScard hr2
  have hs_ex : ∃ s₀ : V n, S s₀ := cardV_pos_iff.mp (by omega : 0 < cardV n S)
  rcases hs_ex with ⟨s₀, hs₀⟩
  have hr_eq : r = ℓ :=
    (G.regular_touch_all_exact_one hreg (by omega) cd.CompPiece
      (fun i j hij x hi hj => hij (cd.piece_disjoint hi hj))
      (htouch s₀ hs₀)).1
  have hS_exact : ∀ s, S s → ∀ i : Fin r, cardV n (fun u => cd.CompPiece i u ∧ G.adj s u) = 1 :=
    fun s hs => (G.regular_touch_all_exact_one hreg (by omega) cd.CompPiece
      (fun i j hij x hi hj => hij (cd.piece_disjoint hi hj)) (htouch s hs)).2.1
  have hS_in_comps : ∀ s, S s → ∀ u, G.adj s u → ∃ i : Fin r, cd.CompPiece i u :=
    fun s hs => (G.regular_touch_all_exact_one hreg (by omega) cd.CompPiece
      (fun i j hij x hi hj => hij (cd.piece_disjoint hi hj)) (htouch s hs)).2.2
  have hv_not_adj_S : ∀ s, S s → ¬ G.adj v s := by
    intro s hs hadj
    rcases hS_in_comps s hs v (G.adj_symm hadj) with ⟨i, hi⟩
    exact (G.compOf_subset hi).1 rfl
  have hS_one_A : ∀ j : Fin r, ∀ a : Fin n, S (.inl a) →
      cardFin n (fun b => cd.CompPiece j (.inr b) ∧ G.adjAB a b) = 1 := by
    intro j a haS
    have hc := hS_exact (.inl a) haS j
    rw [cardV_eq_add] at hc
    have h0 : cardFin n (fun a' => cd.CompPiece j (.inl a') ∧ G.adj (.inl a) (.inl a')) = 0 :=
      cardFin_eq_zero_iff.mpr (fun a' h => h.2)
    rw [h0, Nat.zero_add] at hc
    exact hc
  have hS_one_B : ∀ j : Fin r, ∀ b : Fin n, S (.inr b) →
      cardFin n (fun a => cd.CompPiece j (.inl a) ∧ G.adjAB a b) = 1 := by
    intro j b hbS
    have hc := hS_exact (.inr b) hbS j
    rw [cardV_eq_add] at hc
    have h0 : cardFin n (fun b' => cd.CompPiece j (.inr b') ∧ G.adj (.inr b) (.inr b')) = 0 :=
      cardFin_eq_zero_iff.mpr (fun b' h => h.2)
    rw [h0, Nat.add_zero] at hc
    exact hc
  let d : Fin r → Nat := fun j => cardFin n (fun b => cd.CompPiece j (.inr b) ∧ G.adjAB v₀ b)
  have hd_sum : finSum r d = ℓ := by
    have h1 : finSum r d = finSum r (fun j => cardFin n (fun b => G.adjAB v₀ b ∧ cd.CompPiece j (.inr b))) :=
      finSum_congr (fun j => cardFin_congr (fun _ => And.comm))
    have h2 : finSum r (fun j => cardFin n (fun b => G.adjAB v₀ b ∧ cd.CompPiece j (.inr b))) =
        cardFin n (fun b => G.adjAB v₀ b ∧ ∃ j : Fin r, cd.CompPiece j (.inr b)) := by
      have hm := finSum_card_disjoint (List.finRange n) (fun b => G.adjAB v₀ b) r
        (fun j b => cd.CompPiece j (.inr b))
        (fun b _ i j hi hj => cd.piece_disjoint hi hj)
      simpa [cardFin] using hm
    have h3 : cardFin n (fun b => G.adjAB v₀ b ∧ ∃ j : Fin r, cd.CompPiece j (.inr b)) =
        cardFin n (fun b => G.adjAB v₀ b) := by
      apply cardFin_congr
      intro b
      constructor
      · intro h; exact h.1
      · intro hadj
        refine ⟨hadj, ?_⟩
        have hnotS : ¬ S (.inr b) := fun hbS => hv_not_adj_S (.inr b) hbS hadj
        exact cd.cover (.inr b) ⟨fun h => Sum.inr_ne_inl h, hnotS⟩
    have h4 : cardFin n (fun b => G.adjAB v₀ b) = ℓ := by
      have hv := hreg (.inl v₀)
      simpa [deg_inl, degA] using hv
    rw [h1, h2, h3, h4]
  let sA := cardFin n (fun a => S (.inl a))
  let sB := cardFin n (fun b => S (.inr b))
  have hs_sum : sA + sB = ℓ - 1 := by
    have := cardV_eq_add S; dsimp only [sA, sB]; omega
  have hedge_eq : ∀ j : Fin r,
      cardFin n (fun a => cd.CompPiece j (.inl a)) * ℓ + sA + d j =
      cardFin n (fun b => cd.CompPiece j (.inr b)) * ℓ + sB := by
    intro j
    have hA := G.component_edge_eq_A hreg (fun _ => Sum.inr_ne_inl) cd j (hS_one_B j)
    have hB := G.component_edge_eq_B_delA hreg v₀ hSv₀ cd j (hS_one_A j)
    dsimp only [sA, sB, d]
    omega
  have hd_le : ∀ j : Fin r, d j ≤ ℓ := fun j => by
    have hge := finSum_ge_of_elem d j
    omega
  have hdiff_cases : ∀ j : Fin r,
      cardFin n (fun b => cd.CompPiece j (.inr b)) = cardFin n (fun a => cd.CompPiece j (.inl a)) ∨
      cardFin n (fun b => cd.CompPiece j (.inr b)) = cardFin n (fun a => cd.CompPiece j (.inl a)) + 1 := by
    intro j
    have heqj := hedge_eq j
    have hdj := hd_le j
    by_cases hlt : cardFin n (fun b => cd.CompPiece j (.inr b)) <
        cardFin n (fun a => cd.CompPiece j (.inl a))
    · have hm : (cardFin n (fun b => cd.CompPiece j (.inr b)) + 1) * ℓ ≤
          cardFin n (fun a => cd.CompPiece j (.inl a)) * ℓ := Nat.mul_le_mul_right ℓ hlt
      rw [Nat.add_mul, Nat.one_mul] at hm
      omega
    · by_cases hgt : cardFin n (fun a => cd.CompPiece j (.inl a)) + 2 ≤
          cardFin n (fun b => cd.CompPiece j (.inr b))
      · have hm : (cardFin n (fun a => cd.CompPiece j (.inl a)) + 2) * ℓ ≤
            cardFin n (fun b => cd.CompPiece j (.inr b)) * ℓ := Nat.mul_le_mul_right ℓ hgt
        rw [Nat.add_mul] at hm
        omega
      · omega
  by_cases hall_plus1 : ∀ j : Fin r,
      cardFin n (fun b => cd.CompPiece j (.inr b)) = cardFin n (fun a => cd.CompPiece j (.inl a)) + 1
  · have hd_const : ∀ j : Fin r, d j = 2 * sB + 1 := by
      intro j
      have heqj := hedge_eq j
      rw [hall_plus1 j, Nat.add_mul, Nat.one_mul] at heqj
      omega
    have hs_eq_mul : ℓ = r * (2 * sB + 1) := by
      calc ℓ = finSum r d := hd_sum.symm
        _ = finSum r (fun _ => 2 * sB + 1) := finSum_congr hd_const
        _ = r * (2 * sB + 1) := finSum_const r (2 * sB + 1)
    have hsB0 : sB = 0 := by
      by_cases hne : sB = 0
      · exact hne
      · have hm : ℓ * 3 ≤ r * (2 * sB + 1) := by
          rw [hr_eq]
          exact Nat.mul_le_mul_left ℓ (by omega)
        omega
    let W : V n → Prop := fun x => S x ∨ x = v
    let cdW := G.componentDecomp_of_del_vertex v cd
    have hWA_only : ∀ b : Fin n, ¬ W (.inr b) := by
      intro b hb
      rcases hb with hbS | hbv
      · have hpos : 0 < sB := cardFin_pos_iff.mpr ⟨b, hbS⟩
        omega
      · exact Sum.inr_ne_inl hbv
    have hW_card : cardV n W = ℓ := by
      have hdisj : ∀ x, ¬ (S x ∧ x = v) := fun x ⟨h1, h2⟩ => hSv₀ (h2 ▸ h1)
      have hu := cardV_union_disjoint hdisj
      have h1 := cardV_singleton v
      change cardV n W = cardV n S + cardV n (fun x => x = v) at hu
      omega
    have hW_card_A : cardFin n (fun a => W (.inl a)) = ℓ := by
      have hB0 : cardFin n (fun b => W (.inr b)) = 0 :=
        cardFin_eq_zero_iff.mpr (fun b hb => hWA_only b hb)
      have heq := cardV_eq_add W
      omega
    have hplus1W : ∀ j : Fin r,
        cardFin n (fun b => cdW.CompPiece j (.inr b)) =
          cardFin n (fun a => cdW.CompPiece j (.inl a)) + 1 := by
      intro j
      have hcA : cardFin n (fun a => cdW.CompPiece j (.inl a)) =
          cardFin n (fun a => cd.CompPiece j (.inl a)) :=
        cardFin_congr (fun a => G.compPiece_of_del_vertex v cd j (.inl a))
      have hcB : cardFin n (fun b => cdW.CompPiece j (.inr b)) =
          cardFin n (fun b => cd.CompPiece j (.inr b)) :=
        cardFin_congr (fun b => G.compPiece_of_del_vertex v cd j (.inr b))
      have h := hall_plus1 j
      omega
    exact G.contradict_all_plus_one_of_brace hb (by omega) hreg hnotK hWA_only hW_card_A cdW hplus1W
  · have hex_zero : ∃ j0 : Fin r,
        cardFin n (fun b => cd.CompPiece j0 (.inr b)) = cardFin n (fun a => cd.CompPiece j0 (.inl a)) := by
      exact Classical.byContradiction fun hnone =>
        hall_plus1 (fun j => (hdiff_cases j).resolve_left (fun h => hnone ⟨j, h⟩))
    rcases hex_zero with ⟨j0, hj0⟩
    have hsA_le_sB : sA ≤ sB := by
      have h := hedge_eq j0
      rw [hj0] at h
      omega
    by_cases hall_zero : ∀ j : Fin r,
        cardFin n (fun b => cd.CompPiece j (.inr b)) = cardFin n (fun a => cd.CompPiece j (.inl a))
    · have hd_const : ∀ j : Fin r, d j = sB - sA := by
        intro j
        have h := hedge_eq j
        rw [hall_zero j] at h
        omega
      have hs_eq_mul : ℓ = r * (sB - sA) := by
        calc ℓ = finSum r d := hd_sum.symm
          _ = finSum r (fun _ => sB - sA) := finSum_congr hd_const
          _ = r * (sB - sA) := finSum_const r (sB - sA)
      have hdiff1 : sB - sA = 1 := by
        by_cases h0 : sB - sA = 0
        · rw [h0, Nat.mul_zero] at hs_eq_mul; omega
        · by_cases h1 : sB - sA = 1
          · exact h1
          · have hm : ℓ * 2 ≤ r * (sB - sA) := by
              rw [hr_eq]
              exact Nat.mul_le_mul_left ℓ (by omega)
            omega
      have hd1 : ∀ j : Fin r, d j = 1 := fun j => (hd_const j).trans hdiff1
      let W : V n → Prop := fun x => S x ∨ x = v
      let cdW := G.componentDecomp_of_del_vertex v cd
      have hW_card : cardV n W = ℓ := by
        have hdisj : ∀ x, ¬ (S x ∧ x = v) := fun x ⟨h1, h2⟩ => hSv₀ (h2 ▸ h1)
        have hu := cardV_union_disjoint hdisj
        have h1 := cardV_singleton v
        change cardV n W = cardV n S + cardV n (fun x => x = v) at hu
        omega
      have hwA2 : 2 ≤ cardFin n (fun a => W (.inl a)) := by
        have hdisj : ∀ a : Fin n, ¬ (S (.inl a) ∧ (.inl a : V n) = v) := by
          intro a ⟨haS, haeq⟩
          exact hSv₀ (haeq ▸ haS)
        have hu := cardFin_union_disjoint hdisj
        have h1 : cardFin n (fun a : Fin n => (.inl a : V n) = v) = 1 := by
          rw [← cardFin_singleton v₀]
          exact cardFin_congr (fun a => ⟨fun h => Sum.inl.inj h, fun h => congrArg Sum.inl h⟩)
        have heq : cardFin n (fun a => W (.inl a)) = sA + 1 := by
          change cardFin n (fun a => S (.inl a) ∨ (.inl a : V n) = v) = sA + 1
          dsimp only [sA]; omega
        omega
      have hwB2 : 2 ≤ cardFin n (fun b => W (.inr b)) := by
        have heq : cardFin n (fun b => W (.inr b)) = sB := by
          apply cardFin_congr
          intro b
          exact ⟨fun h => h.elim id (fun hb => False.elim (Sum.inr_ne_inl hb)), Or.inl⟩
        omega
      let Ds : Fin (cardV n W) → V n → Prop := fun i => cdW.CompPiece ⟨i.1, by omega⟩
      refine G.parity_swap_no_full_two_two hconf W hwA2 hwB2 Ds
        (fun i => cdW.piece_connected _)
        (fun i j hij x hi hj => by
          have h := cdW.piece_disjoint hi hj
          have hv : i.1 = j.1 := congrArg (@Fin.val r) h
          exact hij (Fin.ext hv))
        (fun i x hxW hxD => (G.compOf_subset hxD).2 hxW)
        (fun i w hw => by
          rcases hw with hwS | rfl
          · rcases htouch w hwS ⟨i.1, by omega⟩ with ⟨u, huD, hadj⟩
            exact ⟨u, (G.compPiece_of_del_vertex v cd ⟨i.1, by omega⟩ u).mpr huD, hadj⟩
          · have hpos : 0 < d ⟨i.1, by omega⟩ := by rw [hd1 _]; omega
            rcases cardFin_pos_iff.mp hpos with ⟨b, hbD, hadj⟩
            exact ⟨.inr b, (G.compPiece_of_del_vertex v cd ⟨i.1, by omega⟩ (.inr b)).mpr hbD, hadj⟩)
        (fun x y hx hadj => by
          rcases cdW.piece_closed ⟨0, by rw [hW_card] at *; omega⟩ hx trivial hadj with hW | hD
          · exact Or.inr hW
          · exact Or.inl hD)
    · have hex_plus1 : ∃ j1 : Fin r,
          cardFin n (fun b => cd.CompPiece j1 (.inr b)) = cardFin n (fun a => cd.CompPiece j1 (.inl a)) + 1 := by
        exact Classical.byContradiction fun hnone =>
          hall_zero (fun j => (hdiff_cases j).resolve_right (fun h => hnone ⟨j, h⟩))
      rcases hex_plus1 with ⟨j1, hj1⟩
      have hd_j1 : sA = sB ∧ d j1 = ℓ := by
        have h := hedge_eq j1
        rw [hj1, Nat.add_mul, Nat.one_mul] at h
        have hdj1 := hd_le j1
        omega
      have hsA2 : 2 ≤ sA := by omega
      have hsB2 : 2 ≤ sB := by omega
      have hd_other : ∀ j : Fin r, j ≠ j1 → d j = 0 := by
        intro j hne
        have hadd := finSum_ge_add_of_ne d hne
        omega
      let skipIdx : Fin (cardV n S) → Fin r := fun i =>
        if i.1 < j1.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩
      have hskip_ne : ∀ i : Fin (cardV n S), skipIdx i ≠ j1 := by
        intro i heq
        have hval := congrArg (@Fin.val r) heq
        dsimp only [skipIdx] at hval
        by_cases hlt : i.1 < j1.1
        · simp [hlt] at hval; omega
        · simp [hlt] at hval; omega
      have hskip_inj : ∀ i j : Fin (cardV n S), skipIdx i = skipIdx j → i = j := by
        intro i j heq
        have hval := congrArg (@Fin.val r) heq
        dsimp only [skipIdx] at hval
        by_cases hi : i.1 < j1.1 <;> by_cases hj : j.1 < j1.1 <;> simp [hi, hj] at hval <;>
          exact Fin.ext (by omega)
      let Ds : Fin (cardV n S) → V n → Prop := fun i => cd.CompPiece (skipIdx i)
      refine G.parity_swap_no_full_two_two hconf S hsA2 hsB2 Ds
        (fun i => cd.piece_connected _)
        (fun i j hij x hi hj => hij (hskip_inj i j (cd.piece_disjoint hi hj)))
        (fun i x hxS hxD => (G.compOf_subset hxD).2 hxS)
        (fun i s hs => htouch s hs (skipIdx i))
        (fun x y hx hadj => by
          have hnev : y ≠ v := by
            intro heq
            subst heq
            cases x with
            | inl a => exact hadj
            | inr b =>
              have h0 : d (skipIdx ⟨0, by omega⟩) = 0 :=
                hd_other (skipIdx ⟨0, by omega⟩) (hskip_ne ⟨0, by omega⟩)
              have hpos : 0 < d (skipIdx ⟨0, by omega⟩) :=
                cardFin_pos_iff.mpr ⟨b, hx, hadj⟩
              omega
          rcases cd.piece_closed (skipIdx ⟨0, by omega⟩) hx hnev hadj with hS | hD
          · exact Or.inr hS
          · exact Or.inl hD)

/-- **Theorem 6.5 (High-Connectivity Resolution of the Gorsky–Kuske Conjecture)**:
Every `ℓ`-regular cycle-conformal brace (`ℓ ≥ 4`) with `κ(G) ≥ ℓ - 1` is complete bipartite `K_{ℓ,ℓ}`. -/
theorem theorem_6_5_gorsky_kuske_high_connectivity (G : BipGraph n) {ℓ : Nat}
    (hb : G.IsBrace) (hℓ : 4 ≤ ℓ) (hreg : G.IsRegular ℓ)
    (hconf : G.IsCycleConformal)
    (hκ : G.HasConnectivity ℓ ∨ G.HasConnectivity (ℓ - 1)) :
    G.IsCompleteBipartite := by
  exact Classical.byContradiction fun hnotK => by
    rcases hκ with hκℓ | hκℓ1
    · exact G.case1_kappa_eq_deg hb hℓ hreg hconf hκℓ hnotK
    · by_cases h4 : ℓ = 4
      · rcases hκℓ1.2 with ⟨T, _, hTcut, hTcard⟩
        have h4le := G.corollary_6_1_brace_4_connected hb hℓ hreg T hTcut
        omega
      · exact G.case2_kappa_eq_deg_sub_one hb (by omega) hreg hconf hκℓ1 hnotK

/-- **Corollary 6.5a (Full Resolution of Gorsky–Kuske for `ℓ = 4`)**:
Every `4`-regular cycle-conformal brace is complete bipartite `K_{4,4}`. -/
theorem corollary_6_5a_four_regular (G : BipGraph n)
    (hb : G.IsBrace) (hreg : G.IsRegular 4) (hconf : G.IsCycleConformal) :
    G.IsCompleteBipartite := by
  exact Classical.byContradiction fun hnotK => by
    rcases G.corollary_6_1_brace_connectivity_range hb (Nat.le_refl 4) hreg hnotK with ⟨k, hk4, hkℓ, hκk⟩
    have hk_eq : k = 4 := by omega
    subst hk_eq
    exact hnotK (G.theorem_6_5_gorsky_kuske_high_connectivity hb (Nat.le_refl 4) hreg hconf (Or.inl hκk))

/-- **Corollary 6.5b (Full Resolution of Gorsky–Kuske for `ℓ = 5`)**:
Every `5`-regular cycle-conformal brace is complete bipartite `K_{5,5}`. -/
theorem corollary_6_5b_five_regular (G : BipGraph n)
    (hb : G.IsBrace) (hreg : G.IsRegular 5) (hconf : G.IsCycleConformal) :
    G.IsCompleteBipartite := by
  exact Classical.byContradiction fun hnotK => by
    rcases G.corollary_6_1_brace_connectivity_range hb (by omega : 4 ≤ 5) hreg hnotK with ⟨k, hk4, hkℓ, hκk⟩
    have hdisj : k = 5 ∨ k = 4 := by omega
    rcases hdisj with rfl | rfl
    · exact hnotK (G.theorem_6_5_gorsky_kuske_high_connectivity hb (by omega : 4 ≤ 5) hreg hconf (Or.inl hκk))
    · exact hnotK (G.theorem_6_5_gorsky_kuske_high_connectivity hb (by omega : 4 ≤ 5) hreg hconf (Or.inr hκk))

/-- Any complete bipartite `ℓ`-regular brace (`n ≥ 2`) necessarily has `n = ℓ` (i.e. is `K_{ℓ,ℓ}`). -/
theorem isCompleteBipartite_order_eq (G : BipGraph n) {ℓ : Nat}
    (hb : G.IsBrace) (hreg : G.IsRegular ℓ) (hK : G.IsCompleteBipartite) : n = ℓ := by
  have hn2 : 2 ≤ n := G.isBrace_n_ge_two hb
  let a₀ : Fin n := ⟨0, by omega⟩
  have hdeg_n : G.degA a₀ = n := by
    calc G.degA a₀
      _ = cardFin n (fun b => G.adjAB a₀ b) := rfl
      _ = cardFin n (fun _ => True) := cardFin_congr (fun b => ⟨fun _ => trivial, fun _ => hK a₀ b⟩)
      _ = n := cardFin_true n
  have hdeg_ℓ : G.degA a₀ = ℓ := by simpa [deg_inl] using hreg (.inl a₀)
  omega

/-- Direct `(ℓ - 1)`-connectedness formulation of Theorem 6.5 returning `G.IsCompleteBipartite ∧ n = ℓ`. -/
theorem theorem_6_5_gorsky_kuske_k_connected (G : BipGraph n) {ℓ : Nat}
    (hb : G.IsBrace) (hℓ : 4 ≤ ℓ) (hreg : G.IsRegular ℓ)
    (hconf : G.IsCycleConformal)
    (hκ : ∀ S : V n → Prop, G.IsVertexCut S → ℓ - 1 ≤ cardV n S) :
    G.IsCompleteBipartite ∧ n = ℓ := by
  have hK : G.IsCompleteBipartite := Classical.byContradiction fun hnotK => by
    rcases G.corollary_6_1_brace_connectivity_range hb hℓ hreg hnotK with ⟨k, _, hkℓ, hκk⟩
    rcases hκk.2 with ⟨Sk, _, hSkcut, hSkcard⟩
    have hge := hκ Sk hSkcut
    have hdisj : k = ℓ ∨ k = ℓ - 1 := by omega
    rcases hdisj with rfl | rfl
    · exact hnotK (G.theorem_6_5_gorsky_kuske_high_connectivity hb hℓ hreg hconf (Or.inl hκk))
    · exact hnotK (G.theorem_6_5_gorsky_kuske_high_connectivity hb hℓ hreg hconf (Or.inr hκk))
  exact ⟨hK, G.isCompleteBipartite_order_eq hb hreg hK⟩

theorem corollary_6_5a_four_regular_exact (G : BipGraph n)
    (hb : G.IsBrace) (hreg : G.IsRegular 4) (hconf : G.IsCycleConformal) :
    G.IsCompleteBipartite ∧ n = 4 := by
  have hK := G.corollary_6_5a_four_regular hb hreg hconf
  exact ⟨hK, G.isCompleteBipartite_order_eq hb hreg hK⟩

theorem corollary_6_5b_five_regular_exact (G : BipGraph n)
    (hb : G.IsBrace) (hreg : G.IsRegular 5) (hconf : G.IsCycleConformal) :
    G.IsCompleteBipartite ∧ n = 5 := by
  have hK := G.corollary_6_5b_five_regular hb hreg hconf
  exact ⟨hK, G.isCompleteBipartite_order_eq hb hreg hK⟩

end MainCases
end BipGraph
end GorskyKuske
