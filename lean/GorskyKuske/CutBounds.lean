/-
Copyright (c) 2026 Open Math Problems Contributors.
Theorem 6.6 (Universal Cut Bounds for `4 ≤ k = κ(G) ≤ ℓ - 1`):
  1. `theorem_6_6_cut_crossing_identity` & `theorem_6_6_cut_crossing_conformal_bound`:
     Universal Cut-Crossing Identity `2(|V(C) ∩ T| - |V(C) ∩ S|) = |E(C) ∩ E(T, A \ S)| ≤ 2(|T| - |S|)`
     and Hall-failure obstruction when crossings exceed `2(|T| - |S|)`.
  2. `theorem_6_6_exact_cut_balance`:
     Exact Cut-Balance Principle `2(|D₁ ∩ B| - |D₁ ∩ A|) = e₁(C) - f₁(C)` for any conformal cycle `C ⊇ T`.
  3. `theorem_6_6_component_index_bound`:
     Every `k`-cut `T` (`4 ≤ k = κ(G) < ℓ`) satisfies `i_G(T) ≤ k - 1`.
  4. `theorem_6_6_atom_cyclability_bound`:
     Every atom vertex `v ∈ C₁` satisfies `ζ(G - v) ≥ k + 1`.
-/
import GorskyKuske.MainTheorem

namespace GorskyKuske

open Classical

namespace BipGraph

section CutBoundHelpers
variable {n : Nat}

theorem finSum_ite_one : (L : Nat) → (Q : Fin L → Prop) →
    finSum L (fun i => if Q i then 1 else 0) = listCard (List.finRange L) Q
  | 0, _ => by simp [finSum_zero]
  | L + 1, Q => by
    rw [finSum_succ, List.finRange_succ, listCard_cons, listCard_map]
    have ih := finSum_ite_one L (fun j => Q j.succ)
    change (if Q 0 then 1 else 0) + finSum L (fun j => if Q j.succ then 1 else 0) =
      (if Q 0 then 1 else 0) + listCard (List.finRange L) (fun j => Q j.succ)
    omega

theorem listCard_finRange_getElem {α : Type _} :
    ∀ (l : List α) (P : α → Prop),
      listCard (List.finRange l.length) (fun i => P (l[i.1]'i.2)) = listCard l P
  | [], _ => rfl
  | x :: xs, P => by
    simp only [List.length_cons, List.finRange_succ, listCard_cons, listCard_map]
    have ih := listCard_finRange_getElem xs P
    change (if P x then 1 else 0) + listCard (List.finRange xs.length) (fun j => P (xs[j.1]'j.2)) =
      (if P x then 1 else 0) + listCard xs P
    omega

theorem finSum_cyclic_shift {L : Nat} (hL : 0 < L) (P : Fin L → Prop) :
    finSum L (fun i => if P ⟨(i.1 + 1) % L, Nat.mod_lt _ hL⟩ then 1 else 0) =
      finSum L (fun i => if P i then 1 else 0) := by
  rw [finSum_ite_one, finSum_ite_one]
  let f : Fin L → Fin L := fun i => ⟨(i.1 + 1) % L, Nat.mod_lt _ hL⟩
  let g : Fin L → Fin L := fun i => if i.1 = 0 then ⟨L - 1, by omega⟩ else ⟨i.1 - 1, by omega⟩
  have hgf : ∀ i : Fin L, f (g i) = i := by
    intro i
    dsimp only [f, g]
    by_cases hi0 : i.1 = 0
    · simp only [hi0, ite_true]
      have h1 : L - 1 + 1 = L := by omega
      apply Fin.ext
      dsimp only
      rw [h1, Nat.mod_self, hi0]
    · simp only [hi0, ite_false]
      have h1 : i.1 - 1 + 1 = i.1 := by omega
      apply Fin.ext
      dsimp only
      rw [h1, Nat.mod_eq_of_lt i.2]
  have hfg : ∀ i : Fin L, g (f i) = i := by
    intro i
    dsimp only [f, g]
    by_cases hlt : i.1 + 1 < L
    · have hm : (i.1 + 1) % L = i.1 + 1 := Nat.mod_eq_of_lt hlt
      simp only [hm]
      have hne : i.1 + 1 ≠ 0 := by omega
      simp only [hne, ite_false]
      apply Fin.ext; dsimp only; omega
    · have htop : i.1 + 1 = L := by omega
      have hm : (i.1 + 1) % L = 0 := by rw [htop, Nat.mod_self]
      simp only [hm, ite_true]
      apply Fin.ext; dsimp only; omega
  have hle1 : listCard (List.finRange L) (fun i => P (f i)) ≤ listCard (List.finRange L) P := by
    apply listCard_le_of_inj (List.nodup_finRange L) f (fun i => P (f i)) P
    · intro i _ hi; exact ⟨List.mem_finRange (f i), hi⟩
    · intro i _ _ j _ _ hij
      have := congrArg g hij
      rwa [hfg, hfg] at this
  have hle2 : listCard (List.finRange L) P ≤ listCard (List.finRange L) (fun i => P (f i)) := by
    apply listCard_le_of_inj (List.nodup_finRange L) g P (fun i => P (f i))
    · intro i _ hi; refine ⟨List.mem_finRange (g i), ?_⟩; rw [hgf]; exact hi
    · intro i _ _ j _ _ hij
      have := congrArg f hij
      rwa [hgf, hgf] at this
  dsimp only [f] at hle1 hle2
  omega

theorem finSum_bump : ∀ {r : Nat} (j₀ : Fin r), finSum r (fun j => if j = j₀ then 2 else 1) = r + 1
  | 0, j₀ => Fin.elim0 j₀
  | r + 1, j₀ => by
    refine Fin.cases (motive := fun x => finSum (r + 1) (fun j => if j = x then 2 else 1) = r + 1 + 1) ?_ ?_ j₀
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
      rw [h0, hrest, finSum_bump k]
      omega

theorem exists_n_ge_deg_plus_one_of_lt_connectivity (G : BipGraph n) {ℓ k : Nat}
    (hreg : G.IsRegular ℓ) (hκ : G.HasConnectivity k) (hkℓ : k + 1 ≤ ℓ) : ℓ + 1 ≤ n := by
  rcases hκ.2 with ⟨T₀, _, hT₀cut, hT₀card⟩
  rcases G.exists_componentDecomp (fun _ => True) T₀ with ⟨r₀, ⟨cd₀⟩⟩
  have hr₀ : 2 ≤ r₀ := ComponentDecomp.two_le_of_cut G cd₀ hT₀cut
  let i0 : Fin r₀ := ⟨0, by omega⟩
  let i1 : Fin r₀ := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := fun h => by have : (0 : Nat) = 1 := congrArg Fin.val h; omega
  rcases (G.theorem_6_3_component_size_ge hreg (Nat.le_of_eq hT₀card) hkℓ cd₀ i0).2.2.2 with ⟨b₀, hb₀⟩
  rcases (G.theorem_6_3_component_size_ge hreg (Nat.le_of_eq hT₀card) hkℓ cd₀ i1).2.2.1 with ⟨a₁, ha₁⟩
  have hnot_adj : ¬ G.adjAB a₁ b₀ := by
    intro hadj
    rcases cd₀.piece_closed i1 ha₁ trivial ((G.adj_inl_inr a₁ b₀).mpr hadj) with hT | hD1
    · exact (G.compOf_subset hb₀).2 hT
    · exact hi01 (cd₀.piece_disjoint hb₀ hD1)
  have hlt : cardFin n (fun a => G.adjAB a b₀) < cardFin n (fun _ : Fin n => True) :=
    cardFin_strict_mono (fun _ _ => trivial) ⟨a₁, hnot_adj, trivial⟩
  have hdeg : cardFin n (fun a => G.adjAB a b₀) = ℓ := by
    simpa [deg_inr, degB] using hreg (.inr b₀)
  have htrue : cardFin n (fun _ : Fin n => True) = n := cardFin_true n
  omega

end CutBoundHelpers

section CycleCrossings
variable {n : Nat}

/-- Number of edges along simple cycle `C` having one endpoint in `X` and the other in `Y`
(note: since `C` is simple with `len ≥ 4`, each directed crossing `i → i+1` counts an undirected
cycle edge uniquely when `X` and `Y` are disjoint). -/
noncomputable def cycCross (G : BipGraph n) (C : G.SimpleCycle) (X Y : V n → Prop) : Nat :=
  finSum C.verts.length (fun i =>
    if X (C.verts[i.1]'i.2) ∧
       Y (C.verts[(i.1 + 1) % C.verts.length]'(Nat.mod_lt _ (by have := C.len_ge; omega)))
    then 1 else 0) +
  finSum C.verts.length (fun i =>
    if Y (C.verts[i.1]'i.2) ∧
       X (C.verts[(i.1 + 1) % C.verts.length]'(Nat.mod_lt _ (by have := C.len_ge; omega)))
    then 1 else 0)

theorem cycCross_symm (G : BipGraph n) (C : G.SimpleCycle) (X Y : V n → Prop) :
    G.cycCross C X Y = G.cycCross C Y X := by
  unfold cycCross
  exact Nat.add_comm _ _

theorem cycCross_congr_adj (G : BipGraph n) (C : G.SimpleCycle) (X Y₁ Y₂ : V n → Prop)
    (h1 : ∀ u v, G.adj u v → ((X u ∧ Y₁ v) ↔ (X u ∧ Y₂ v)))
    (h2 : ∀ u v, G.adj u v → ((Y₁ u ∧ X v) ↔ (Y₂ u ∧ X v))) :
    G.cycCross C X Y₁ = G.cycCross C X Y₂ := by
  unfold cycCross
  congr 1
  · apply finSum_congr
    intro i
    have he := h1 _ _ (C.edges i)
    simp only [he]
  · apply finSum_congr
    intro i
    have he := h2 _ _ (C.edges i)
    simp only [he]

theorem cycCross_split_right (G : BipGraph n) (C : G.SimpleCycle) (X Y Y₁ Y₂ : V n → Prop)
    (hdisj : ∀ y, ¬ (Y₁ y ∧ Y₂ y)) (hun : ∀ y, Y y ↔ Y₁ y ∨ Y₂ y) :
    G.cycCross C X Y = G.cycCross C X Y₁ + G.cycCross C X Y₂ := by
  unfold cycCross
  have hS1 : finSum C.verts.length (fun i =>
      if X (C.verts[i.1]'i.2) ∧ Y (C.verts[(i.1 + 1) % C.verts.length]'(Nat.mod_lt _ (by have := C.len_ge; omega)))
      then 1 else 0) =
      finSum C.verts.length (fun i =>
        if X (C.verts[i.1]'i.2) ∧ Y₁ (C.verts[(i.1 + 1) % C.verts.length]'(Nat.mod_lt _ (by have := C.len_ge; omega)))
        then 1 else 0) +
      finSum C.verts.length (fun i =>
        if X (C.verts[i.1]'i.2) ∧ Y₂ (C.verts[(i.1 + 1) % C.verts.length]'(Nat.mod_lt _ (by have := C.len_ge; omega)))
        then 1 else 0) := by
    rw [← finSum_add]
    apply finSum_congr
    intro i
    by_cases hx : X (C.verts[i.1]'i.2)
    · have h := hun (C.verts[(i.1 + 1) % C.verts.length]'(Nat.mod_lt _ (by have := C.len_ge; omega)))
      have hd := hdisj (C.verts[(i.1 + 1) % C.verts.length]'(Nat.mod_lt _ (by have := C.len_ge; omega)))
      by_cases hy1 : Y₁ (C.verts[(i.1 + 1) % C.verts.length]'(Nat.mod_lt _ (by have := C.len_ge; omega))) <;>
        by_cases hy2 : Y₂ (C.verts[(i.1 + 1) % C.verts.length]'(Nat.mod_lt _ (by have := C.len_ge; omega))) <;>
        simp_all
    · simp [hx]
  have hS2 : finSum C.verts.length (fun i =>
      if Y (C.verts[i.1]'i.2) ∧ X (C.verts[(i.1 + 1) % C.verts.length]'(Nat.mod_lt _ (by have := C.len_ge; omega)))
      then 1 else 0) =
      finSum C.verts.length (fun i =>
        if Y₁ (C.verts[i.1]'i.2) ∧ X (C.verts[(i.1 + 1) % C.verts.length]'(Nat.mod_lt _ (by have := C.len_ge; omega)))
        then 1 else 0) +
      finSum C.verts.length (fun i =>
        if Y₂ (C.verts[i.1]'i.2) ∧ X (C.verts[(i.1 + 1) % C.verts.length]'(Nat.mod_lt _ (by have := C.len_ge; omega)))
        then 1 else 0) := by
    rw [← finSum_add]
    apply finSum_congr
    intro i
    by_cases hx : X (C.verts[(i.1 + 1) % C.verts.length]'(Nat.mod_lt _ (by have := C.len_ge; omega)))
    · have h := hun (C.verts[i.1]'i.2)
      have hd := hdisj (C.verts[i.1]'i.2)
      by_cases hy1 : Y₁ (C.verts[i.1]'i.2) <;>
        by_cases hy2 : Y₂ (C.verts[i.1]'i.2) <;>
        simp_all
    · simp [hx]
  rw [hS1, hS2]
  omega

/-- Every vertex `x ∈ V(C) ∩ X` of an independent set `X` has degree `2` along `C` into `V \ X`. -/
theorem cycCross_indep_compl (G : BipGraph n) (C : G.SimpleCycle) (X : V n → Prop)
    (hXind : ∀ u v, X u → G.adj u v → ¬ X v) :
    G.cycCross C X (fun y => ¬ X y) = 2 * cardV n (fun x => x ∈ C.verts ∧ X x) := by
  have hcard : finSum C.verts.length (fun i => if X (C.verts[i.1]'i.2) then 1 else 0) =
      cardV n (fun x => x ∈ C.verts ∧ X x) := by
    rw [finSum_ite_one, listCard_finRange_getElem, listCard_sub_cardV C.nodup X]
  have hshift : finSum C.verts.length (fun i =>
      if X (C.verts[(i.1 + 1) % C.verts.length]'(Nat.mod_lt _ (by have := C.len_ge; omega)))
      then 1 else 0) =
      cardV n (fun x => x ∈ C.verts ∧ X x) :=
    (finSum_cyclic_shift (by have := C.len_ge; omega) (fun i => X (C.verts[i.1]'i.2))).trans hcard
  have hcomb : ∀ a b c : Nat, a = c → b = c → a + b = 2 * c := fun _ _ _ ha hb => by omega
  unfold cycCross
  apply hcomb
  · rw [← hcard]
    apply finSum_congr
    intro i
    by_cases hx : X (C.verts[i.1]'i.2)
    · have hnv := hXind _ _ hx (C.edges i)
      split <;> simp_all
    · split <;> simp_all
  · rw [← hshift]
    apply finSum_congr
    intro i
    by_cases hv : X (C.verts[(i.1 + 1) % C.verts.length]'(Nat.mod_lt _ (by have := C.len_ge; omega)))
    · have hnu := hXind _ _ hv (G.adj_symm (C.edges i))
      split <;> simp_all
    · split <;> simp_all

/-- Removing a simple bipartite cycle of length 2m leaves n-m vertices on each shore. -/
theorem SimpleCycle.residual_shore_sizes {G : BipGraph n} (C : G.SimpleCycle) :
    cardFin n (fun a => (.inl a : V n) ∉ C.verts) = n - C.verts.length / 2 ∧
    cardFin n (fun b => (.inr b : V n) ∉ C.verts) = n - C.verts.length / 2 := by
  classical
  have leftCount := G.cycCross_indep_compl C isPartA
    (fun _ _ h ha => (G.adj_flips_partA ha).mp h)
  have rightCount := G.cycCross_indep_compl C (fun x => ¬ isPartA x)
    (fun _ _ h ha h' => h ((G.adj_flips_partA ha).mpr h'))
  simp only [Classical.not_not] at rightCount
  rw [G.cycCross_symm] at rightCount
  rw [cardV_eq_add] at leftCount rightCount
  simp only [isPartA, and_true, and_false, not_true_eq_false, not_false_eq_true,
    cardFin_false, Nat.add_zero, Nat.zero_add] at leftCount rightCount
  have total := listCard_sub_cardV C.nodup (fun _ => True)
  simp only [listCard_true, and_true, cardV_eq_add] at total
  have outA := cardFin_compl (fun a : Fin n => (.inl a : V n) ∈ C.verts)
  have outB := cardFin_compl (fun b : Fin n => (.inr b : V n) ∈ C.verts)
  have sameCounts := leftCount.symm.trans rightCount
  constructor <;> omega

/-- **Theorem 6.6(1a) (Universal Cut-Crossing Identity)**:
For any `S ⊆ A` with `T = N_G(S) ⊆ B` and any simple cycle `C ⊆ G`:
`2|V(C) ∩ T| = 2|V(C) ∩ S| + |E(C) ∩ E(T, A \ S)|`. -/
theorem theorem_6_6_cut_crossing_identity (G : BipGraph n) (S : Fin n → Prop)
    (C : G.SimpleCycle) :
    let T : Fin n → Prop := fun b => ∃ a, S a ∧ G.adjAB a b
    let TB : V n → Prop := fun x => match x with | .inl _ => False | .inr b => T b
    let Aout : V n → Prop := fun x => match x with | .inl a => ¬ S a | .inr _ => False
    2 * cardFin n (fun b => T b ∧ (.inr b) ∈ C.verts) =
      2 * cardFin n (fun a => S a ∧ (.inl a) ∈ C.verts) + G.cycCross C TB Aout := by
  intro T TB Aout
  let SA : V n → Prop := fun x => match x with | .inl a => S a | .inr _ => False
  have hSA_ind : ∀ u v, SA u → G.adj u v → ¬ SA v := by
    intro u v hu hadj hv
    cases u <;> cases v <;> simp_all [SA, adj]
  have hTB_ind : ∀ u v, TB u → G.adj u v → ¬ TB v := by
    intro u v hu hadj hv
    cases u <;> cases v <;> simp_all [TB, adj]
  have hS_cross : G.cycCross C SA (fun y => ¬ SA y) = G.cycCross C SA TB := by
    apply G.cycCross_congr_adj C SA (fun y => ¬ SA y) TB
    · intro u v hadj
      cases u with
      | inr _ => simp [SA]
      | inl a =>
        cases v with
        | inl _ => exact False.elim hadj
        | inr b =>
          simp only [SA, TB]
          exact ⟨fun ⟨hS, _⟩ => ⟨hS, a, hS, hadj⟩, fun ⟨hS, _⟩ => ⟨hS, id⟩⟩
    · intro u v hadj
      cases v with
      | inr _ => simp [SA]
      | inl a =>
        cases u with
        | inl _ => exact False.elim hadj
        | inr b =>
          simp only [SA, TB]
          exact ⟨fun ⟨_, hS⟩ => ⟨⟨a, hS, G.adj_symm hadj⟩, hS⟩, fun ⟨_, hS⟩ => ⟨id, hS⟩⟩
  let Aall : V n → Prop := fun x => match x with | .inl _ => True | .inr _ => False
  have hTB_to_Aall : G.cycCross C TB (fun y => ¬ TB y) = G.cycCross C TB Aall := by
    apply G.cycCross_congr_adj C TB (fun y => ¬ TB y) Aall
    · intro u v hadj
      cases u <;> cases v <;> simp_all [TB, Aall, adj]
    · intro u v hadj
      cases u <;> cases v <;> simp_all [TB, Aall, adj]
  have hAall_split : G.cycCross C TB Aall = G.cycCross C TB SA + G.cycCross C TB Aout := by
    apply G.cycCross_split_right C TB Aall SA Aout
    · intro y ⟨h1, h2⟩
      cases y <;> simp_all [SA, Aout]
    · intro y
      cases y with
      | inl a => simp only [Aall, SA, Aout]; exact ⟨fun _ => Classical.em (S a), fun _ => trivial⟩
      | inr b => simp [Aall, SA, Aout]
  have hSA_card : cardV n (fun x => x ∈ C.verts ∧ SA x) =
      cardFin n (fun a => S a ∧ (.inl a) ∈ C.verts) := by
    rw [cardV_eq_add]
    have hB0 : cardFin n (fun b => Sum.inr b ∈ C.verts ∧ SA (.inr b)) = 0 :=
      cardFin_eq_zero_iff.mpr (fun b h => h.2)
    rw [hB0, Nat.add_zero]
    exact cardFin_congr (fun a => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩)
  have hTB_card : cardV n (fun x => x ∈ C.verts ∧ TB x) =
      cardFin n (fun b => T b ∧ (.inr b) ∈ C.verts) := by
    rw [cardV_eq_add]
    have hA0 : cardFin n (fun a => Sum.inl a ∈ C.verts ∧ TB (.inl a)) = 0 :=
      cardFin_eq_zero_iff.mpr (fun a h => h.2)
    rw [hA0, Nat.zero_add]
    exact cardFin_congr (fun b => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩)
  have hE1 := G.cycCross_indep_compl C SA hSA_ind
  have hE2 := G.cycCross_indep_compl C TB hTB_ind
  have hsym := G.cycCross_symm C TB SA
  omega

/-- The crossing bound only requires a perfect matching after this particular cycle. -/
theorem cut_crossing_bound_of_conformal (G : BipGraph n)
    (S : Fin n → Prop) (C : G.SimpleCycle)
    (hpm : G.HasPerfectMatchingOut (fun v => v ∉ C.verts)) :
    let T : Fin n → Prop := fun b => ∃ a, S a ∧ G.adjAB a b
    let TB : V n → Prop := fun x => match x with | .inl _ => False | .inr b => T b
    let Aout : V n → Prop := fun x => match x with | .inl a => ¬ S a | .inr _ => False
    G.cycCross C TB Aout + 2 * cardFin n S ≤ 2 * cardFin n T := by
  intro T TB Aout
  have hid := G.theorem_6_6_cut_crossing_identity S C
  dsimp only at hid
  rcases hpm with ⟨pm⟩
  have hhall := G.hall_of_perfectMatchingOut pm (fun a => S a ∧ (.inl a) ∉ C.verts) (fun _ h => h.2)
  have hsub : cardFin n (fun b => (.inr b) ∉ C.verts ∧ ∃ a, (S a ∧ (.inl a) ∉ C.verts) ∧ G.adjAB a b) ≤
      cardFin n (fun b => T b ∧ (.inr b) ∉ C.verts) := by
    apply cardFin_mono
    rintro b ⟨hbn, a, ⟨haS, _⟩, hadj⟩
    exact ⟨⟨a, haS, hadj⟩, hbn⟩
  have hspS := cardFin_add_compl S (fun a => (.inl a) ∈ C.verts)
  have hspT := cardFin_add_compl T (fun b => (.inr b) ∈ C.verts)
  dsimp only [T, TB, Aout] at *
  omega

/-- **Theorem 6.6(1b) (Cycle-Conformal Crossing Bound)**:
If `G` is cycle-conformal, then for every `S ⊆ A` with `T = N_G(S)` and every simple cycle `C`,
`|E(C) ∩ E(T, A \ S)| + 2|S| ≤ 2|T|` (equivalently `2(|T| - |S|) + 2 ≤ |E(C) ∩ E(T, A \ S)|` refutes
cycle-conformality). -/
theorem theorem_6_6_cut_crossing_conformal_bound (G : BipGraph n)
    (hconf : G.IsCycleConformal) (S : Fin n → Prop) (C : G.SimpleCycle) :
    let T : Fin n → Prop := fun b => ∃ a, S a ∧ G.adjAB a b
    let TB : V n → Prop := fun x => match x with | .inl _ => False | .inr b => T b
    let Aout : V n → Prop := fun x => match x with | .inl a => ¬ S a | .inr _ => False
    G.cycCross C TB Aout + 2 * cardFin n S ≤ 2 * cardFin n T :=
  G.cut_crossing_bound_of_conformal S C (hconf C)

/-- **Theorem 6.6(2) (Exact Cut-Balance Principle)**:
For any disjoint `D₁, T ⊆ V(G)` with `N_G(D₁) ⊆ T` and any simple cycle `C ⊇ T`:
1. Pure graph identity:
   `2|V(C) ∩ D₁B| + e_B(C) = 2|V(C) ∩ D₁A| + e_A(C)`
   where `e_B(C) := cycCross C TB D₁A` (`f₁(C)`) and `e_A(C) := cycCross C TA D₁B` (`e₁(C)`).
2. Under `G.IsCycleConformal`:
   `2|D₁B| + cycCross C TB D₁A = 2|D₁A| + cycCross C TA D₁B`. -/
theorem theorem_6_6_exact_cut_balance_id (G : BipGraph n) (T D₁ : V n → Prop)
    (hdisj : ∀ x, D₁ x → ¬ T x) (hclosed : ∀ x y, D₁ x → G.adj x y → D₁ y ∨ T y)
    (C : G.SimpleCycle) :
    let D₁A : V n → Prop := fun x => match x with | .inl a => D₁ (.inl a) | .inr _ => False
    let D₁B : V n → Prop := fun x => match x with | .inl _ => False | .inr b => D₁ (.inr b)
    let TA : V n → Prop := fun x => match x with | .inl a => T (.inl a) | .inr _ => False
    let TB : V n → Prop := fun x => match x with | .inl _ => False | .inr b => T (.inr b)
    2 * cardFin n (fun b => D₁ (.inr b) ∧ (.inr b) ∈ C.verts) + G.cycCross C TB D₁A =
      2 * cardFin n (fun a => D₁ (.inl a) ∧ (.inl a) ∈ C.verts) + G.cycCross C TA D₁B := by
  intro D₁A D₁B TA TB
  have hDA_ind : ∀ u v, D₁A u → G.adj u v → ¬ D₁A v := by
    intro u v hu hadj hv
    cases u <;> cases v <;> simp_all [D₁A, adj]
  have hDB_ind : ∀ u v, D₁B u → G.adj u v → ¬ D₁B v := by
    intro u v hu hadj hv
    cases u <;> cases v <;> simp_all [D₁B, adj]
  have hDA_out : G.cycCross C D₁A (fun y => ¬ D₁A y) =
      G.cycCross C D₁A (fun y => D₁B y ∨ TB y) := by
    apply G.cycCross_congr_adj C D₁A
    · intro u v hadj
      cases u with
      | inr _ => simp [D₁A]
      | inl a =>
        cases v with
        | inl _ => exact False.elim hadj
        | inr b =>
          simp only [D₁A, D₁B, TB]
          constructor
          · rintro ⟨ha, _⟩
            exact ⟨ha, hclosed (.inl a) (.inr b) ha hadj⟩
          · rintro ⟨ha, _⟩
            exact ⟨ha, id⟩
    · intro u v hadj
      cases v with
      | inr _ => simp [D₁A]
      | inl a =>
        cases u with
        | inl _ => exact False.elim hadj
        | inr b =>
          simp only [D₁A, D₁B, TB]
          constructor
          · rintro ⟨_, ha⟩
            exact ⟨hclosed (.inl a) (.inr b) ha (G.adj_symm hadj), ha⟩
          · rintro ⟨_, ha⟩
            exact ⟨id, ha⟩
  have hDB_out : G.cycCross C D₁B (fun y => ¬ D₁B y) =
      G.cycCross C D₁B (fun y => D₁A y ∨ TA y) := by
    apply G.cycCross_congr_adj C D₁B
    · intro u v hadj
      cases u with
      | inl _ => simp [D₁B]
      | inr b =>
        cases v with
        | inr _ => exact False.elim hadj
        | inl a =>
          simp only [D₁B, D₁A, TA]
          constructor
          · rintro ⟨hb, _⟩
            exact ⟨hb, hclosed (.inr b) (.inl a) hb hadj⟩
          · rintro ⟨hb, _⟩
            exact ⟨hb, id⟩
    · intro u v hadj
      cases v with
      | inl _ => simp [D₁B]
      | inr b =>
        cases u with
        | inr _ => exact False.elim hadj
        | inl a =>
          simp only [D₁B, D₁A, TA]
          constructor
          · rintro ⟨_, hb⟩
            exact ⟨hclosed (.inr b) (.inl a) hb (G.adj_symm hadj), hb⟩
          · rintro ⟨_, hb⟩
            exact ⟨id, hb⟩
  have hsplitA : G.cycCross C D₁A (fun y => D₁B y ∨ TB y) =
      G.cycCross C D₁A D₁B + G.cycCross C D₁A TB := by
    apply G.cycCross_split_right C D₁A _ D₁B TB
    · intro y ⟨h1, h2⟩
      cases y with
      | inl _ => exact h1
      | inr b => exact hdisj (.inr b) h1 h2
    · intro _
      exact Iff.rfl
  have hsplitB : G.cycCross C D₁B (fun y => D₁A y ∨ TA y) =
      G.cycCross C D₁B D₁A + G.cycCross C D₁B TA := by
    apply G.cycCross_split_right C D₁B _ D₁A TA
    · intro y ⟨h1, h2⟩
      cases y with
      | inr _ => exact h1
      | inl a => exact hdisj (.inl a) h1 h2
    · intro _
      exact Iff.rfl
  have hDA_card : cardV n (fun x => x ∈ C.verts ∧ D₁A x) =
      cardFin n (fun a => D₁ (.inl a) ∧ (.inl a) ∈ C.verts) := by
    rw [cardV_eq_add]
    have hB0 : cardFin n (fun b => Sum.inr b ∈ C.verts ∧ D₁A (.inr b)) = 0 :=
      cardFin_eq_zero_iff.mpr (fun b h => h.2)
    rw [hB0, Nat.add_zero]
    exact cardFin_congr (fun a => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩)
  have hDB_card : cardV n (fun x => x ∈ C.verts ∧ D₁B x) =
      cardFin n (fun b => D₁ (.inr b) ∧ (.inr b) ∈ C.verts) := by
    rw [cardV_eq_add]
    have hA0 : cardFin n (fun a => Sum.inl a ∈ C.verts ∧ D₁B (.inl a)) = 0 :=
      cardFin_eq_zero_iff.mpr (fun a h => h.2)
    rw [hA0, Nat.zero_add]
    exact cardFin_congr (fun b => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩)
  have hE1 := G.cycCross_indep_compl C D₁A hDA_ind
  have hE2 := G.cycCross_indep_compl C D₁B hDB_ind
  have hsymAB := G.cycCross_symm C D₁B D₁A
  have hsymTB := G.cycCross_symm C TB D₁A
  have hsymTA := G.cycCross_symm C TA D₁B
  omega

/-- The cut balance follows from a perfect matching after deletion of this cycle. -/
theorem cut_balance_of_conformal (G : BipGraph n) (T D₁ : V n → Prop)
    (hdisj : ∀ x, D₁ x → ¬ T x) (hclosed : ∀ x y, D₁ x → G.adj x y → D₁ y ∨ T y)
    (C : G.SimpleCycle) (hCT : ∀ t, T t → t ∈ C.verts)
    (hpm : G.HasPerfectMatchingOut (fun v => v ∉ C.verts)) :
    let D₁A : V n → Prop := fun x => match x with | .inl a => D₁ (.inl a) | .inr _ => False
    let D₁B : V n → Prop := fun x => match x with | .inl _ => False | .inr b => D₁ (.inr b)
    let TA : V n → Prop := fun x => match x with | .inl a => T (.inl a) | .inr _ => False
    let TB : V n → Prop := fun x => match x with | .inl _ => False | .inr b => T (.inr b)
    2 * cardFin n (fun b => D₁ (.inr b)) + G.cycCross C TB D₁A =
      2 * cardFin n (fun a => D₁ (.inl a)) + G.cycCross C TA D₁B := by
  intro D₁A D₁B TA TB
  have hid := G.theorem_6_6_exact_cut_balance_id T D₁ hdisj hclosed C
  rcases hpm with ⟨pm⟩
  let Drem : V n → Prop := fun x => D₁ x ∧ x ∉ C.verts
  have hDR : ∀ x, Drem x → x ∉ C.verts := fun _ hx => hx.2
  have hclA : ∀ a b, Drem (.inl a) → (.inr b) ∉ C.verts → G.adjAB a b → Drem (.inr b) := by
    intro a b ⟨haD, _⟩ hbnC hadj
    rcases hclosed (.inl a) (.inr b) haD hadj with hbD | hbT
    · exact ⟨hbD, hbnC⟩
    · exact False.elim (hbnC (hCT (.inr b) hbT))
  have hclB : ∀ b a, Drem (.inr b) → (.inl a) ∉ C.verts → G.adjAB a b → Drem (.inl a) := by
    intro b a ⟨hbD, _⟩ hanC hadj
    rcases hclosed (.inr b) (.inl a) hbD (G.adj_symm hadj) with haD | haT
    · exact ⟨haD, hanC⟩
    · exact False.elim (hanC (hCT (.inl a) haT))
  have hleA := G.no_pm_of_isolated_imbalance_A pm hDR hclA
  have hleB := G.no_pm_of_isolated_imbalance_B pm hDR hclB
  have hspA := cardFin_add_compl (fun a => D₁ (.inl a)) (fun a => (.inl a) ∈ C.verts)
  have hspB := cardFin_add_compl (fun b => D₁ (.inr b)) (fun b => (.inr b) ∈ C.verts)
  dsimp only [Drem] at hleA hleB
  dsimp only [D₁A, D₁B, TA, TB] at *
  omega

theorem theorem_6_6_exact_cut_balance (G : BipGraph n)
    (hconf : G.IsCycleConformal) (T D₁ : V n → Prop)
    (hdisj : ∀ x, D₁ x → ¬ T x) (hclosed : ∀ x y, D₁ x → G.adj x y → D₁ y ∨ T y)
    (C : G.SimpleCycle) (hCT : ∀ t, T t → t ∈ C.verts) :
    let D₁A : V n → Prop := fun x => match x with | .inl a => D₁ (.inl a) | .inr _ => False
    let D₁B : V n → Prop := fun x => match x with | .inl _ => False | .inr b => D₁ (.inr b)
    let TA : V n → Prop := fun x => match x with | .inl a => T (.inl a) | .inr _ => False
    let TB : V n → Prop := fun x => match x with | .inl _ => False | .inr b => T (.inr b)
    2 * cardFin n (fun b => D₁ (.inr b)) + G.cycCross C TB D₁A =
      2 * cardFin n (fun a => D₁ (.inl a)) + G.cycCross C TA D₁B :=
  G.cut_balance_of_conformal T D₁ hdisj hclosed C hCT (hconf C)

end CycleCrossings

section UniversalCutBounds
variable {n : Nat}

/-- **Theorem 6.6(3) (Component-Index Bound)**:
Every `k`-cut `T` (`4 ≤ k = κ(G) ≤ ℓ - 1`) of an `ℓ`-regular cycle-conformal brace
separates `G - T` into at most `k - 1` connected components (`i_G(T) ≤ k - 1`). -/
theorem theorem_6_6_component_index_bound (G : BipGraph n) {ℓ k r : Nat}
    (hb : G.IsBrace) (hreg : G.IsRegular ℓ) (hconf : G.IsCycleConformal)
    (hκ : G.HasConnectivity k) (hk4 : 4 ≤ k) (hkℓ : k + 1 ≤ ℓ)
    {T : V n → Prop} (_hTcut : G.IsVertexCut T) (hTcard : cardV n T = k)
    (cd : G.ComponentDecomp (fun _ => True) T r) :
    r ≤ k - 1 := by
  exact Classical.byContradiction fun hbad => by
    have hr_ge : k ≤ r := by omega
    have hr2 : 2 ≤ r := by omega
    have htouch : ∀ t, T t → ∀ i : Fin r, ∃ u, cd.CompPiece i u ∧ G.adj t u :=
      G.min_cut_touches_every_component hκ cd hTcard hr2
    let tA := cardFin n (fun a => T (.inl a))
    let tB := cardFin n (fun b => T (.inr b))
    have ht_sum : tA + tB = k := by
      have := cardV_eq_add T; dsimp only [tA, tB]; omega
    by_cases htA0 : tA = 0
    · have hTA_none : ∀ a : Fin n, ¬ T (.inl a) := fun a ha => by
        have hp : 0 < tA := cardFin_pos_iff.mpr ⟨a, ha⟩
        omega
      have hn : ℓ + 1 ≤ n := G.exists_n_ge_deg_plus_one_of_lt_connectivity hreg hκ hkℓ
      have hext2 : G.IsMExtendable 2 := G.isBrace_two_extendable_of_n_ge_three hb (by omega)
      have hpartA := G.cut_partition_card_A cd
      have hpartB := G.cut_partition_card_B cd
      have hplus2 : ∀ j : Fin r,
          cardFin n (fun b => cd.CompPiece j (.inr b)) + 2 ≤
            cardFin n (fun a => cd.CompPiece j (.inl a)) := by
        intro j
        have hcomp := G.theorem_6_3_component_size_ge hreg (Nat.le_of_eq hTcard) hkℓ cd j
        rcases hcomp.2.2.2 with ⟨b₀, hb₀⟩
        have hb_pos : 1 ≤ cardFin n (fun b => cd.CompPiece j (.inr b)) :=
          cardFin_pos_iff.mpr ⟨b₀, hb₀⟩
        have hb_le_sum : cardFin n (fun b => cd.CompPiece j (.inr b)) ≤
            finSum r (fun i => cardFin n (fun b => cd.CompPiece i (.inr b))) :=
          finSum_ge_of_elem (fun i => cardFin n (fun b => cd.CompPiece i (.inr b))) j
        have hb_le : cardFin n (fun b => cd.CompPiece j (.inr b)) + 2 ≤ n := by
          dsimp only [tB] at hpartB ht_sum; omega
        have hexp := G.lemma_6_0_plummer_expansion_B (m := 2) (by omega) hb.1 (by omega) (by omega) hext2
          (fun b => cd.CompPiece j (.inr b)) hb_pos hb_le
        have hNA_le : cardFin n (fun a => ∃ b, cd.CompPiece j (.inr b) ∧ G.adjAB a b) ≤
            cardFin n (fun a => cd.CompPiece j (.inl a)) := by
          apply cardFin_mono
          rintro a ⟨b, hbD, hadj⟩
          rcases cd.piece_closed j hbD trivial ((G.adj_inr_inl b a).mpr hadj) with hT | hD
          · exact False.elim (hTA_none a hT)
          · exact hD
        omega
      have hsum_le : finSum r (fun j => cardFin n (fun b => cd.CompPiece j (.inr b)) + 2) ≤
          finSum r (fun j => cardFin n (fun a => cd.CompPiece j (.inl a))) :=
        finSum_mono hplus2
      have hsum_add : finSum r (fun j => cardFin n (fun b => cd.CompPiece j (.inr b)) + 2) =
          finSum r (fun j => cardFin n (fun b => cd.CompPiece j (.inr b))) + r * 2 := by
        rw [finSum_add, finSum_const]
      dsimp only [tA, tB] at hpartA hpartB ht_sum
      omega
    · by_cases htB0 : tB = 0
      · have hTB_none : ∀ b : Fin n, ¬ T (.inr b) := fun b hb => by
          have hp : 0 < tB := cardFin_pos_iff.mpr ⟨b, hb⟩
          omega
        have hn : ℓ + 1 ≤ n := G.exists_n_ge_deg_plus_one_of_lt_connectivity hreg hκ hkℓ
        have hext2 : G.IsMExtendable 2 := G.isBrace_two_extendable_of_n_ge_three hb (by omega)
        have hpartA := G.cut_partition_card_A cd
        have hpartB := G.cut_partition_card_B cd
        have hplus2 : ∀ j : Fin r,
            cardFin n (fun a => cd.CompPiece j (.inl a)) + 2 ≤
              cardFin n (fun b => cd.CompPiece j (.inr b)) := by
          intro j
          have hcomp := G.theorem_6_3_component_size_ge hreg (Nat.le_of_eq hTcard) hkℓ cd j
          rcases hcomp.2.2.1 with ⟨a₀, ha₀⟩
          have ha_pos : 1 ≤ cardFin n (fun a => cd.CompPiece j (.inl a)) :=
            cardFin_pos_iff.mpr ⟨a₀, ha₀⟩
          have ha_le_sum : cardFin n (fun a => cd.CompPiece j (.inl a)) ≤
              finSum r (fun i => cardFin n (fun a => cd.CompPiece i (.inl a))) :=
            finSum_ge_of_elem (fun i => cardFin n (fun a => cd.CompPiece i (.inl a))) j
          have ha_le : cardFin n (fun a => cd.CompPiece j (.inl a)) + 2 ≤ n := by
            dsimp only [tA] at hpartA ht_sum; omega
          have hexp := G.lemma_6_0_plummer_expansion (m := 2) (by omega) hb.1 (by omega) (by omega) hext2
            (fun a => cd.CompPiece j (.inl a)) ha_pos ha_le
          have hNB_le : cardFin n (fun b => ∃ a, cd.CompPiece j (.inl a) ∧ G.adjAB a b) ≤
              cardFin n (fun b => cd.CompPiece j (.inr b)) := by
            apply cardFin_mono
            rintro b ⟨a, haD, hadj⟩
            rcases cd.piece_closed j haD trivial ((G.adj_inl_inr a b).mpr hadj) with hT | hD
            · exact False.elim (hTB_none b hT)
            · exact hD
          omega
        have hsum_le : finSum r (fun j => cardFin n (fun a => cd.CompPiece j (.inl a)) + 2) ≤
            finSum r (fun j => cardFin n (fun b => cd.CompPiece j (.inr b))) :=
          finSum_mono hplus2
        have hsum_add : finSum r (fun j => cardFin n (fun a => cd.CompPiece j (.inl a)) + 2) =
            finSum r (fun j => cardFin n (fun a => cd.CompPiece j (.inl a))) + r * 2 := by
          rw [finSum_add, finSum_const]
        dsimp only [tA, tB] at hpartA hpartB ht_sum
        omega
      · have hTA_pos : 1 ≤ tA := by omega
        have hTB_pos : 1 ≤ tB := by omega
        let Ds : Fin (cardV n T) → V n → Prop := fun i => cd.CompPiece ⟨i.1, by omega⟩
        exact G.parity_swap_no_mixed_cut hconf T hTA_pos hTB_pos (by omega) Ds
          (fun i => cd.piece_connected _)
          (fun i j hij x hi hj => by
            have h := cd.piece_disjoint hi hj
            have hv : i.1 = j.1 := congrArg (@Fin.val r) h
            exact hij (Fin.ext hv))
          (fun i x hxT hxD => (G.compOf_subset hxD).2 hxT)
          (fun i t ht => htouch t ht _)
          (fun x y hx hadj => by
            rcases cd.piece_closed ⟨0, by omega⟩ hx trivial hadj with hT | hD
            · exact Or.inr hT
            · exact Or.inl hD)

/-- Helper for Theorem 6.6(4): any monochromatic `A`-cut `W` (`4 ≤ |W| ≤ ℓ`) in an `ℓ`-regular brace
with `n ≥ ℓ + 1` has strictly fewer than `|W|` components (`i_G(W) ≤ |W| - 1`). -/
theorem contradict_mono_A_cut_ge (G : BipGraph n) {ℓ r : Nat}
    (hb : G.IsBrace) (hn : ℓ + 1 ≤ n)
    {W : V n → Prop} (hWA_only : ∀ b : Fin n, ¬ W (.inr b))
    (hm4 : 4 ≤ cardV n W) (hmℓ : cardV n W ≤ ℓ)
    (cdW : G.ComponentDecomp (fun _ => True) W r) (hr_ge : cardV n W ≤ r) : False := by
  have hext2 : G.IsMExtendable 2 := G.isBrace_two_extendable_of_n_ge_three hb (by omega)
  have hpartA := G.cut_partition_card_A cdW
  have hpartB := G.cut_partition_card_B cdW
  have hWB0 : cardFin n (fun b => W (.inr b)) = 0 :=
    cardFin_eq_zero_iff.mpr (fun b hb => hWA_only b hb)
  have hWA_eq : cardFin n (fun a => W (.inl a)) = cardV n W := by
    have := cardV_eq_add W; omega
  have hsum_pos : 0 < finSum r (fun j => cardFin n (fun a => cdW.CompPiece j (.inl a))) := by
    omega
  rcases finSum_exists_pos hsum_pos with ⟨j₀, hj₀_pos⟩
  have hstep : ∀ j : Fin r,
      cardFin n (fun a => cdW.CompPiece j (.inl a)) + (if j = j₀ then 2 else 1) ≤
        cardFin n (fun b => cdW.CompPiece j (.inr b)) := by
    intro j
    by_cases ha0 : cardFin n (fun a => cdW.CompPiece j (.inl a)) = 0
    · have hj_ne : j ≠ j₀ := by intro heq; subst heq; omega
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
  have hsum_le : finSum r (fun j => cardFin n (fun a => cdW.CompPiece j (.inl a)) + (if j = j₀ then 2 else 1)) ≤
      finSum r (fun j => cardFin n (fun b => cdW.CompPiece j (.inr b))) :=
    finSum_mono hstep
  rw [finSum_add, finSum_bump j₀] at hsum_le
  omega

theorem contradict_mono_B_cut_ge (G : BipGraph n) {ℓ r : Nat}
    (hb : G.IsBrace) (hn : ℓ + 1 ≤ n)
    {W : V n → Prop} (hWB_only : ∀ a : Fin n, ¬ W (.inl a))
    (hm4 : 4 ≤ cardV n W) (hmℓ : cardV n W ≤ ℓ)
    (cdW : G.ComponentDecomp (fun _ => True) W r) (hr_ge : cardV n W ≤ r) : False := by
  have hext2 : G.IsMExtendable 2 := G.isBrace_two_extendable_of_n_ge_three hb (by omega)
  have hpartA := G.cut_partition_card_A cdW
  have hpartB := G.cut_partition_card_B cdW
  have hWA0 : cardFin n (fun a => W (.inl a)) = 0 :=
    cardFin_eq_zero_iff.mpr (fun a ha => hWB_only a ha)
  have hWB_eq : cardFin n (fun b => W (.inr b)) = cardV n W := by
    have := cardV_eq_add W; omega
  have hsum_pos : 0 < finSum r (fun j => cardFin n (fun b => cdW.CompPiece j (.inr b))) := by
    omega
  rcases finSum_exists_pos hsum_pos with ⟨j₀, hj₀_pos⟩
  have hstep : ∀ j : Fin r,
      cardFin n (fun b => cdW.CompPiece j (.inr b)) + (if j = j₀ then 2 else 1) ≤
        cardFin n (fun a => cdW.CompPiece j (.inl a)) := by
    intro j
    by_cases hb0 : cardFin n (fun b => cdW.CompPiece j (.inr b)) = 0
    · have hj_ne : j ≠ j₀ := by intro heq; subst heq; omega
      simp only [hb0, hj_ne, ite_false, Nat.zero_add]
      rcases cdW.piece_nonempty j with ⟨w, hw⟩
      cases w with
      | inr b =>
        have hp : 0 < cardFin n (fun b' => cdW.CompPiece j (.inr b')) := cardFin_pos_iff.mpr ⟨b, hw⟩
        omega
      | inl a => exact cardFin_pos_iff.mpr ⟨a, hw⟩
    · have hb_pos : 1 ≤ cardFin n (fun b => cdW.CompPiece j (.inr b)) := by omega
      have hb_le_sum : cardFin n (fun b => cdW.CompPiece j (.inr b)) ≤
          finSum r (fun i => cardFin n (fun b => cdW.CompPiece i (.inr b))) :=
        finSum_ge_of_elem (fun i => cardFin n (fun b => cdW.CompPiece i (.inr b))) j
      have hb_le : cardFin n (fun b => cdW.CompPiece j (.inr b)) + 2 ≤ n := by omega
      have hexp := G.lemma_6_0_plummer_expansion_B (m := 2) (by omega) hb.1 (by omega) (by omega) hext2
        (fun b => cdW.CompPiece j (.inr b)) hb_pos hb_le
      have hNA_le : cardFin n (fun a => ∃ b, cdW.CompPiece j (.inr b) ∧ G.adjAB a b) ≤
          cardFin n (fun a => cdW.CompPiece j (.inl a)) := by
        apply cardFin_mono
        rintro a ⟨b, hbD, hadj⟩
        rcases cdW.piece_closed j hbD trivial ((G.adj_inr_inl b a).mpr hadj) with hW | hD
        · exact False.elim (hWB_only a hW)
        · exact hD
      split <;> omega
  have hsum_le : finSum r (fun j => cardFin n (fun b => cdW.CompPiece j (.inr b)) + (if j = j₀ then 2 else 1)) ≤
      finSum r (fun j => cardFin n (fun a => cdW.CompPiece j (.inl a))) :=
    finSum_mono hstep
  rw [finSum_add, finSum_bump j₀] at hsum_le
  omega

/-- **Theorem 6.6(4) (Atom Cyclability Bound)**:
For every `ℓ`-regular cycle-conformal brace with `4 ≤ k = κ(G) ≤ ℓ - 1`, any atom `C₁`,
any `v ∈ C₁`, and any `(k + 1)`-subset `Q ⊆ V(G - v)`, there exists a simple cycle in `G - v`
passing through every vertex of `Q` (so `ζ(G - v) ≥ k + 1`). -/
theorem theorem_6_6_atom_cyclability_bound (G : BipGraph n) {ℓ k : Nat} {C1 T : V n → Prop}
    (hb : G.IsBrace) (hreg : G.IsRegular ℓ) (hconf : G.IsCycleConformal)
    (hκ : G.HasConnectivity k) (hk4 : 4 ≤ k) (hkℓ : k + 1 ≤ ℓ)
    (hatom : G.IsAtom k C1 T) {v : V n} (hv : C1 v)
    (Q : V n → Prop) (hQU : ∀ x, Q x → x ≠ v) (hQcard : cardV n Q = k + 1) :
    ∃ C : G.SimpleCycle, (∀ x ∈ C.verts, x ≠ v) ∧ ∀ x, Q x → x ∈ C.verts := by
  exact Classical.byContradiction fun hno => by
    have hn : ℓ + 1 ≤ n := G.exists_n_ge_deg_plus_one_of_lt_connectivity hreg hκ hkℓ
    have hext2 : G.IsMExtendable 2 := G.isBrace_two_extendable_of_n_ge_three hb (by omega)
    let U : V n → Prop := fun x => x ≠ v
    have hκH := G.theorem_6_3_atom_deletion_connectivity hreg hκ (by omega) hkℓ hatom hv
    have hno_cyc : ∃ Q' : V n → Prop, (∀ x, Q' x → U x) ∧ cardV n Q' = k + 1 ∧
        ∀ C : G.SimpleCycle, (∀ x ∈ C.verts, U x) → ¬ ∀ x, Q' x → x ∈ C.verts := by
      refine ⟨Q, hQU, hQcard, fun C hCU hCQ => hno ⟨C, hCU, hCQ⟩⟩
    rcases watkins_mesner_theorem_1 G U k (by omega) hκH hno_cyc with
      ⟨S, r, cd, hSU, hScard, hr_ge⟩
    have hnSv : ¬ S v := fun h => hSU v h rfl
    let W : V n → Prop := fun x => S x ∨ x = v
    let cdW := G.componentDecomp_of_del_vertex v cd
    have hW_card : cardV n W = k + 1 := by
      have hdisj : ∀ x, ¬ (S x ∧ x = v) := fun x ⟨h1, h2⟩ => hnSv (h2 ▸ h1)
      have hu := cardV_union_disjoint hdisj
      have h1 := cardV_singleton v
      change cardV n W = cardV n S + cardV n (fun x => x = v) at hu
      omega
    let sA := cardFin n (fun a => S (.inl a))
    let sB := cardFin n (fun b => S (.inr b))
    have hs_sum : sA + sB = k := by
      have := cardV_eq_add S; dsimp only [sA, sB]; omega
    by_cases hsB0 : sB = 0
    · have hSB_none : ∀ b : Fin n, ¬ S (.inr b) := fun b hb => by
        have hp : 0 < sB := cardFin_pos_iff.mpr ⟨b, hb⟩; omega
      by_cases hvi : ∃ v₀ : Fin n, v = .inl v₀
      · rcases hvi with ⟨v₀, hv_eq⟩
        have hWA_only : ∀ b : Fin n, ¬ W (.inr b) := by
          intro b hb
          rcases hb with hbS | hbv
          · exact hSB_none b hbS
          · exact Sum.inr_ne_inl (hbv.trans hv_eq)
        exact G.contradict_mono_A_cut_ge hb hn hWA_only (by omega) (by omega) cdW (by omega)
      · have hvb : ∃ v₀ : Fin n, v = .inr v₀ := by
          cases hv' : v with
          | inl a => exact False.elim (hvi ⟨a, hv'⟩)
          | inr b => exact ⟨b, rfl⟩
        rcases hvb with ⟨v₀, hv_eq⟩
        have hpartA := G.cut_partition_card_A cdW
        have hpartB := G.cut_partition_card_B cdW
        have hWA_card : cardFin n (fun a => W (.inl a)) = k := by
          have hc : cardFin n (fun a => W (.inl a)) = sA := by
            apply cardFin_congr
            intro a
            constructor
            · rintro (haS | hav)
              · exact haS
              · exact False.elim (Sum.inl_ne_inr (hav.trans hv_eq))
            · exact Or.inl
          omega
        have hWB_card : cardFin n (fun b => W (.inr b)) = 1 := by
          have hc : cardFin n (fun b => W (.inr b)) = cardFin n (fun b => b = v₀) := by
            apply cardFin_congr
            intro b
            constructor
            · rintro (hbS | hbv)
              · exact False.elim (hSB_none b hbS)
              · exact Sum.inr.inj (hbv.trans hv_eq)
            · intro hb; subst hb; exact Or.inr hv_eq.symm
          rw [hc, cardFin_singleton v₀]
        have hstep : ∀ j : Fin r,
            cardFin n (fun a => cdW.CompPiece j (.inl a)) + 1 ≤
              cardFin n (fun b => cdW.CompPiece j (.inr b)) := by
          intro j
          by_cases ha0 : cardFin n (fun a => cdW.CompPiece j (.inl a)) = 0
          · rcases cdW.piece_nonempty j with ⟨w, hw⟩
            cases w with
            | inl a =>
              have hp : 0 < cardFin n (fun a' => cdW.CompPiece j (.inl a')) :=
                (@cardFin_pos_iff n (fun a' => cdW.CompPiece j (.inl a'))).mpr ⟨a, hw⟩
              omega
            | inr b =>
              have hp : 0 < cardFin n (fun b' => cdW.CompPiece j (.inr b')) :=
                (@cardFin_pos_iff n (fun b' => cdW.CompPiece j (.inr b'))).mpr ⟨b, hw⟩
              omega
          · have ha_pos : 1 ≤ cardFin n (fun a => cdW.CompPiece j (.inl a)) := by omega
            have ha_le_sum : cardFin n (fun a => cdW.CompPiece j (.inl a)) ≤
                finSum r (fun i => cardFin n (fun a => cdW.CompPiece i (.inl a))) :=
              finSum_ge_of_elem (fun i => cardFin n (fun a => cdW.CompPiece i (.inl a))) j
            dsimp only [W] at hWA_card hWB_card
            have ha_le : cardFin n (fun a => cdW.CompPiece j (.inl a)) + 2 ≤ n := by omega
            have hexp := G.lemma_6_0_plummer_expansion (m := 2) (by omega) hb.1 (by omega) (by omega) hext2
              (fun a => cdW.CompPiece j (.inl a)) ha_pos ha_le
            have hNB_le : cardFin n (fun b => ∃ a, cdW.CompPiece j (.inl a) ∧ G.adjAB a b) ≤
                cardFin n (fun b => cdW.CompPiece j (.inr b) ∨ b = v₀) := by
              apply cardFin_mono
              rintro b ⟨a, haD, hadj⟩
              rcases cdW.piece_closed j haD trivial ((G.adj_inl_inr a b).mpr hadj) with hW | hD
              · rcases hW with hbS | hbv
                · exact False.elim (hSB_none b hbS)
                · exact Or.inr (Sum.inr.inj (hbv.trans hv_eq))
              · exact Or.inl hD
            have hle_plus1 : cardFin n (fun b => cdW.CompPiece j (.inr b) ∨ b = v₀) ≤
                cardFin n (fun b => cdW.CompPiece j (.inr b)) + 1 := by
              have hu := cardFin_union_add_inter (fun b => cdW.CompPiece j (.inr b)) (fun b => b = v₀)
              rw [cardFin_singleton] at hu
              omega
            omega
        have hsum_le : finSum r (fun j => cardFin n (fun a => cdW.CompPiece j (.inl a)) + 1) ≤
            finSum r (fun j => cardFin n (fun b => cdW.CompPiece j (.inr b))) :=
          finSum_mono hstep
        rw [finSum_add, finSum_const, Nat.mul_one] at hsum_le
        dsimp only [W] at hWA_card hWB_card
        omega
    · by_cases hsA0 : sA = 0
      · have hSA_none : ∀ a : Fin n, ¬ S (.inl a) := fun a ha => by
          have hp : 0 < sA := cardFin_pos_iff.mpr ⟨a, ha⟩; omega
        by_cases hvb : ∃ v₀ : Fin n, v = .inr v₀
        · rcases hvb with ⟨v₀, hv_eq⟩
          have hWB_only : ∀ a : Fin n, ¬ W (.inl a) := by
            intro a ha
            rcases ha with haS | hav
            · exact hSA_none a haS
            · exact Sum.inl_ne_inr (hav.trans hv_eq)
          exact G.contradict_mono_B_cut_ge hb hn hWB_only (by omega) (by omega) cdW (by omega)
        · have hva : ∃ v₀ : Fin n, v = .inl v₀ := by
            cases hv' : v with
            | inl a => exact ⟨a, rfl⟩
            | inr b => exact False.elim (hvb ⟨b, hv'⟩)
          rcases hva with ⟨v₀, hv_eq⟩
          have hpartA := G.cut_partition_card_A cdW
          have hpartB := G.cut_partition_card_B cdW
          have hWB_card : cardFin n (fun b => W (.inr b)) = k := by
            have hc : cardFin n (fun b => W (.inr b)) = sB := by
              apply cardFin_congr
              intro b
              constructor
              · rintro (hbS | hbv)
                · exact hbS
                · exact False.elim (Sum.inr_ne_inl (hbv.trans hv_eq))
              · exact Or.inl
            omega
          have hWA_card : cardFin n (fun a => W (.inl a)) = 1 := by
            have hc : cardFin n (fun a => W (.inl a)) = cardFin n (fun a => a = v₀) := by
              apply cardFin_congr
              intro a
              constructor
              · rintro (haS | hav)
                · exact False.elim (hSA_none a haS)
                · exact Sum.inl.inj (hav.trans hv_eq)
              · intro ha; subst ha; exact Or.inr hv_eq.symm
            rw [hc, cardFin_singleton v₀]
          have hstep : ∀ j : Fin r,
              cardFin n (fun b => cdW.CompPiece j (.inr b)) + 1 ≤
                cardFin n (fun a => cdW.CompPiece j (.inl a)) := by
            intro j
            by_cases hb0 : cardFin n (fun b => cdW.CompPiece j (.inr b)) = 0
            · rcases cdW.piece_nonempty j with ⟨w, hw⟩
              cases w with
              | inr b =>
                have hp : 0 < cardFin n (fun b' => cdW.CompPiece j (.inr b')) :=
                  (@cardFin_pos_iff n (fun b' => cdW.CompPiece j (.inr b'))).mpr ⟨b, hw⟩
                omega
              | inl a =>
                have hp : 0 < cardFin n (fun a' => cdW.CompPiece j (.inl a')) :=
                  (@cardFin_pos_iff n (fun a' => cdW.CompPiece j (.inl a'))).mpr ⟨a, hw⟩
                omega
            · have hb_pos : 1 ≤ cardFin n (fun b => cdW.CompPiece j (.inr b)) := by omega
              have hb_le_sum : cardFin n (fun b => cdW.CompPiece j (.inr b)) ≤
                  finSum r (fun i => cardFin n (fun b => cdW.CompPiece i (.inr b))) :=
                finSum_ge_of_elem (fun i => cardFin n (fun b => cdW.CompPiece i (.inr b))) j
              dsimp only [W] at hWA_card hWB_card
              have hb_le : cardFin n (fun b => cdW.CompPiece j (.inr b)) + 2 ≤ n := by omega
              have hexp := G.lemma_6_0_plummer_expansion_B (m := 2) (by omega) hb.1 (by omega) (by omega) hext2
                (fun b => cdW.CompPiece j (.inr b)) hb_pos hb_le
              have hNA_le : cardFin n (fun a => ∃ b, cdW.CompPiece j (.inr b) ∧ G.adjAB a b) ≤
                  cardFin n (fun a => cdW.CompPiece j (.inl a) ∨ a = v₀) := by
                apply cardFin_mono
                rintro a ⟨b, hbD, hadj⟩
                rcases cdW.piece_closed j hbD trivial ((G.adj_inr_inl b a).mpr hadj) with hW | hD
                · rcases hW with haS | hav
                  · exact False.elim (hSA_none a haS)
                  · exact Or.inr (Sum.inl.inj (hav.trans hv_eq))
                · exact Or.inl hD
              have hle_plus1 : cardFin n (fun a => cdW.CompPiece j (.inl a) ∨ a = v₀) ≤
                  cardFin n (fun a => cdW.CompPiece j (.inl a)) + 1 := by
                have hu := cardFin_union_add_inter (fun a => cdW.CompPiece j (.inl a)) (fun a => a = v₀)
                rw [cardFin_singleton] at hu
                omega
              omega
          have hsum_le : finSum r (fun j => cardFin n (fun b => cdW.CompPiece j (.inr b)) + 1) ≤
              finSum r (fun j => cardFin n (fun a => cdW.CompPiece j (.inl a))) :=
            finSum_mono hstep
          rw [finSum_add, finSum_const, Nat.mul_one] at hsum_le
          dsimp only [W] at hWA_card hWB_card
          omega
      · have hsA_pos : 1 ≤ sA := by omega
        have hsB_pos : 1 ≤ sB := by omega
        have hr2 : 2 ≤ r := by omega
        have htouch_S : ∀ s, S s → ∀ i : Fin r, ∃ u, cd.CompPiece i u ∧ G.adj s u :=
          G.min_cut_touches_every_component hκH cd hScard hr2
        by_cases hv_touch_all : ∀ i : Fin r, ∃ u, cd.CompPiece i u ∧ G.adj v u
        · have hwA_pos : 1 ≤ cardFin n (fun a => W (.inl a)) := by
            have hle : sA ≤ cardFin n (fun a => W (.inl a)) :=
              cardFin_mono (fun _ h => Or.inl h)
            omega
          have hwB_pos : 1 ≤ cardFin n (fun b => W (.inr b)) := by
            have hle : sB ≤ cardFin n (fun b => W (.inr b)) :=
              cardFin_mono (fun _ h => Or.inl h)
            omega
          let Ds : Fin (cardV n W) → V n → Prop := fun i => cdW.CompPiece ⟨i.1, by omega⟩
          exact G.parity_swap_no_mixed_cut hconf W hwA_pos hwB_pos (by omega) Ds
            (fun i => cdW.piece_connected _)
            (fun i j hij x hi hj => by
              have h := cdW.piece_disjoint hi hj
              have hv' : i.1 = j.1 := congrArg (@Fin.val r) h
              exact hij (Fin.ext hv'))
            (fun i x hxW hxD => (G.compOf_subset hxD).2 hxW)
            (fun i w hw => by
              have hir : i.1 < r := by have hi2 := i.2; omega
              rcases hw with hwS | hwv
              · rcases htouch_S w hwS ⟨i.1, hir⟩ with ⟨u, huD, hadj⟩
                exact ⟨u, (G.compPiece_of_del_vertex v cd ⟨i.1, hir⟩ u).mpr huD, hadj⟩
              · rcases hv_touch_all ⟨i.1, hir⟩ with ⟨u, huD, hadj⟩
                exact ⟨u, (G.compPiece_of_del_vertex v cd ⟨i.1, hir⟩ u).mpr huD, hwv ▸ hadj⟩)
            (fun x y hx hadj => by
              rcases cdW.piece_closed ⟨0, by omega⟩ hx trivial hadj with hW | hD
              · exact Or.inr hW
              · exact Or.inl hD)
        · have hex_miss : ∃ j₀ : Fin r, ∀ u, cd.CompPiece j₀ u → ¬ G.adj v u := by
            exact Classical.byContradiction fun hnone =>
              hv_touch_all (fun i => Classical.byContradiction fun hno_u =>
                hnone ⟨i, fun u hu hadj => hno_u ⟨u, hu, hadj⟩⟩)
          rcases hex_miss with ⟨j₀, hj₀_miss⟩
          let pickIdx : Fin (cardV n S) → Fin r := fun i =>
            if i.1 = 0 then j₀
            else if i.1 ≤ j₀.1 then ⟨i.1 - 1, by omega⟩
            else ⟨i.1, by omega⟩
          have hpick_zero : pickIdx ⟨0, by omega⟩ = j₀ := by
            simp [pickIdx]
          have hpick_inj : ∀ i j : Fin (cardV n S), pickIdx i = pickIdx j → i = j := by
            intro i j heq
            have hval := congrArg (@Fin.val r) heq
            dsimp only [pickIdx] at hval
            by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
            · exact Fin.ext (by omega)
            · by_cases hjle : j.1 ≤ j₀.1 <;> simp [hi0, hj0, hjle] at hval <;> omega
            · by_cases hile : i.1 ≤ j₀.1 <;> simp [hi0, hj0, hile] at hval <;> omega
            · by_cases hile : i.1 ≤ j₀.1 <;> by_cases hjle : j.1 ≤ j₀.1 <;>
                simp [hi0, hj0, hile, hjle] at hval <;> exact Fin.ext (by omega)
          let Ds : Fin (cardV n S) → V n → Prop := fun i => cd.CompPiece (pickIdx i)
          exact G.parity_swap_no_mixed_cut hconf S hsA_pos hsB_pos (by omega) Ds
            (fun i => cd.piece_connected _)
            (fun i j hij x hi hj => hij (hpick_inj i j (cd.piece_disjoint hi hj)))
            (fun i x hxS hxD => (G.compOf_subset hxD).2 hxS)
            (fun i s hs => htouch_S s hs (pickIdx i))
            (fun x y hx hadj => by
              have hx' : cd.CompPiece j₀ x := by simpa [Ds, hpick_zero] using hx
              have hnev : y ≠ v := fun heq => hj₀_miss x hx' (G.adj_symm (heq ▸ hadj))
              rcases cd.piece_closed j₀ hx' hnev hadj with hS | hD
              · exact Or.inr hS
              · exact Or.inl (by simpa [Ds, hpick_zero] using hD))

end UniversalCutBounds
end BipGraph
end GorskyKuske
