/-
Copyright (c) 2026 Open Math Problems Contributors.
Generalizations and sharpness examples (without external graph-theoretic axioms; relies solely on
Lean core `[propext, Classical.choice, Quot.sound]`):
1. `SGraph.partition_lemma_general`: Sharp degree-constrained vertex partition on arbitrary finite
   simple graphs `SGraph N` for every integer `b ≥ 0`, assuming only `d_G(w) ≥ k + 2 * b` on `w ∈ T`
   and no absence of edges between `C1` and `C2` (corresponding via complement `H = (G[T])^c` to the
   Lovász–Borodin–Kostochka / Schweser–Stiebitz degree-constrained partition principle).
2. `SGraph.partition_lemma_sharp`: Exact sharpness at `d_G(w) = k + 2 * b - 1` (even when `E(C1, C2) = ∅`).
3. `BipGraph.knMinusEdge`, `kn_minus_edge_is_brace`, `kn_minus_edge_short_cycle_conformal`, and
   `kn_minus_edge_exists_nonconformal_cycle`: For every `n ≥ 4`, `K_{n,n} - ab` is a brace in which
   every simple cycle of length `≤ 2n - 4` is conformal, while there exists a nonconformal simple
   cycle of length `2n - 2` (so the shortest nonconformal cycle has length exactly `2n - 2`).
-/
import GorskyKuske.StrongConjecture

namespace GorskyKuske

open Classical

/-! ### Part 1: Sharp General Degree-Constrained Partition Lemma on `SGraph N` -/

namespace SGraph

section GeneralPartition
variable {N : Nat}

private theorem exists_max_subset_fin (l : List (Fin N)) (f : (Fin N → Prop) → Nat)
    (hf_ext : ∀ P Q : Fin N → Prop, (∀ x, P x ↔ Q x) → f P = f Q) :
    ∃ M : Fin N → Prop, (∀ x, M x → x ∈ l) ∧
      ∀ M' : Fin N → Prop, (∀ x, M' x → x ∈ l) → f M' ≤ f M := by
  induction l generalizing f with
  | nil =>
    refine ⟨fun _ => False, fun _ h => False.elim h, fun M' hM' => ?_⟩
    have hEq : ∀ x, M' x ↔ False := fun x => ⟨fun hx => List.not_mem_nil (hM' x hx), False.elim⟩
    rw [hf_ext M' (fun _ => False) hEq]
    exact Nat.le_refl _
  | cons a as ih =>
    have hf₀ := ih f hf_ext
    let g : (Fin N → Prop) → Nat := fun S => f (fun x => x = a ∨ S x)
    have hg_ext : ∀ P Q : Fin N → Prop, (∀ x, P x ↔ Q x) → g P = g Q := by
      intro P Q hPQ
      refine hf_ext _ _ (fun x => ?_)
      constructor
      · rintro (rfl | hx); exact Or.inl rfl; exact Or.inr ((hPQ x).mp hx)
      · rintro (rfl | hx); exact Or.inl rfl; exact Or.inr ((hPQ x).mpr hx)
    rcases hf₀ with ⟨M₀, hM₀_mem, hM₀_max⟩
    rcases ih g hg_ext with ⟨S₁, hS₁_mem, hS₁_max⟩
    let M₁ : Fin N → Prop := fun x => x = a ∨ S₁ x
    by_cases hcmp : f M₀ ≤ f M₁
    · refine ⟨M₁, fun x hx => by
          rcases hx with rfl | hx
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem a (hS₁_mem x hx), ?_⟩
      intro M' hM'
      by_cases ha : M' a
      · let S' : Fin N → Prop := fun x => M' x ∧ x ≠ a
        have hS'_mem : ∀ x, S' x → x ∈ as := fun x ⟨hxM, hxa⟩ => by
          rcases List.mem_cons.mp (hM' x hxM) with rfl | hmem
          · exact False.elim (hxa rfl)
          · exact hmem
        have heq : f M' = g S' := hf_ext M' (fun x => x = a ∨ S' x) fun x => by
          constructor
          · intro hx; by_cases hxa : x = a; exact Or.inl hxa; exact Or.inr ⟨hx, hxa⟩
          · rintro (rfl | ⟨hx, _⟩) <;> assumption
        have hle := hS₁_max S' hS'_mem
        change g S' ≤ f M₁ at hle
        rw [← heq] at hle; exact hle
      · have hM'_mem : ∀ x, M' x → x ∈ as := fun x hxM => by
          rcases List.mem_cons.mp (hM' x hxM) with rfl | hmem
          · exact False.elim (ha hxM)
          · exact hmem
        exact Nat.le_trans (hM₀_max M' hM'_mem) hcmp
    · refine ⟨M₀, fun x hx => List.mem_cons_of_mem a (hM₀_mem x hx), ?_⟩
      intro M' hM'
      by_cases ha : M' a
      · let S' : Fin N → Prop := fun x => M' x ∧ x ≠ a
        have hS'_mem : ∀ x, S' x → x ∈ as := fun x ⟨hxM, hxa⟩ => by
          rcases List.mem_cons.mp (hM' x hxM) with rfl | hmem
          · exact False.elim (hxa rfl)
          · exact hmem
        have heq : f M' = g S' := hf_ext M' (fun x => x = a ∨ S' x) fun x => by
          constructor
          · intro hx; by_cases hxa : x = a; exact Or.inl hxa; exact Or.inr ⟨hx, hxa⟩
          · rintro (rfl | ⟨hx, _⟩) <;> assumption
        have hle := hS₁_max S' hS'_mem
        change g S' ≤ f M₁ at hle
        omega
      · have hM'_mem : ∀ x, M' x → x ∈ as := fun x hxM => by
          rcases List.mem_cons.mp (hM' x hxM) with rfl | hmem
          · exact False.elim (ha hxM)
          · exact hmem
        exact hM₀_max M' hM'_mem

private theorem listSum_split_pred_fin (l : List (Fin N))
    (P Q R : Fin N → Prop)
    [dP : ∀ x, Decidable (P x)] [dQ : ∀ x, Decidable (Q x)] [dR : ∀ x, Decidable (R x)]
    (h : ∀ x, R x ↔ P x ∨ Q x) (hdisj : ∀ x, ¬ (P x ∧ Q x)) (f : Fin N → Nat) :
    listSum l (fun x => if R x then f x else 0) =
      listSum l (fun x => if P x then f x else 0) +
      listSum l (fun x => if Q x then f x else 0) := by
  have h1 : listSum l (fun x => if R x then f x else 0) =
      listSum l (fun x => (if P x then f x else 0) + (if Q x then f x else 0)) := by
    apply listSum_congr; intro x _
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

private theorem listSum_ite_one_eq_listCard_fin (P : Fin N → Prop) [∀ x, Decidable (P x)] :
    ∀ l : List (Fin N), listSum l (fun x => if P x then 1 else 0) = listCard l P
  | [] => rfl
  | a :: as => by
    simp only [listSum_cons, listCard_cons]
    have ih := listSum_ite_one_eq_listCard_fin P as
    by_cases ha : P a <;> simp [ha, ih]

private theorem listSum_eq_zero_of_all_zero_fin (g : Fin N → Nat) :
    ∀ l : List (Fin N), (∀ x ∈ l, g x = 0) → listSum l g = 0
  | [], _ => rfl
  | a :: as, hz => by
    rw [listSum_cons, hz a List.mem_cons_self,
      listSum_eq_zero_of_all_zero_fin g as (fun x hx => hz x (List.mem_cons_of_mem a hx))]

private theorem listSum_ite_eq_singleton_fin (w : Fin N) (f : Fin N → Nat)
    [d : ∀ x, Decidable (x = w)] :
    ∀ l : List (Fin N), l.Nodup → w ∈ l → listSum l (fun x => @ite Nat (x = w) (d x) (f x) 0) = f w
  | [], _, hw => False.elim (List.not_mem_nil hw)
  | a :: as, hnd, hw => by
    rw [listSum_cons]
    rcases List.mem_cons.mp hw with hwa | hmem
    · subst hwa
      have hz : listSum as (fun x => @ite Nat (x = w) (d x) (f x) 0) = 0 :=
        listSum_eq_zero_of_all_zero_fin _ as (fun x hxs => by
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
      exact listSum_ite_eq_singleton_fin w f as (List.nodup_cons.mp hnd).2 hmem

private noncomputable def doubleEdges (G : SGraph N) (S : Fin N → Prop) : Nat :=
  listSum (List.finRange N) (fun x => if S x then cardFin N (fun y => S y ∧ G.adj x y) else 0)

private theorem doubleEdges_congr (G : SGraph N) {P Q : Fin N → Prop} (hPQ : ∀ x, P x ↔ Q x) :
    G.doubleEdges P = G.doubleEdges Q := by
  dsimp only [doubleEdges]
  apply listSum_congr; intro x _
  have hc : cardFin N (fun y => P y ∧ G.adj x y) = cardFin N (fun y => Q y ∧ G.adj x y) :=
    cardFin_congr (fun y => ⟨fun ⟨hp, ha⟩ => ⟨(hPQ y).mp hp, ha⟩, fun ⟨hq, ha⟩ => ⟨(hPQ y).mpr hq, ha⟩⟩)
  by_cases hp : P x
  · have hq := (hPQ x).mp hp; simp [hp, hq, hc]
  · have hnq : ¬ Q x := fun hq => hp ((hPQ x).mpr hq); simp [hp, hnq]

private theorem twiceEdges_remove (G : SGraph N) (M : Fin N → Prop) (w : Fin N) (hw : M w) :
    G.doubleEdges (fun x => M x ∧ x ≠ w) + 2 * cardFin N (fun y => M y ∧ G.adj w y) =
    G.doubleEdges M := by
  let M' : Fin N → Prop := fun x => M x ∧ x ≠ w
  change G.doubleEdges M' + 2 * cardFin N (fun y => M y ∧ G.adj w y) = G.doubleEdges M
  dsimp only [doubleEdges]
  have hdisj_self : ∀ x, cardFin N (fun y => M y ∧ G.adj x y) =
      cardFin N (fun y => M' y ∧ G.adj x y) + (if M w ∧ G.adj x w then 1 else 0) := by
    intro x
    have hc := cardFin_add_compl (fun y => M y ∧ G.adj x y) (fun y => y = w)
    have h1 : cardFin N (fun y => (M y ∧ G.adj x y) ∧ ¬ (y = w)) =
        cardFin N (fun y => M' y ∧ G.adj x y) :=
      cardFin_congr (fun y => ⟨fun ⟨⟨hm, ha⟩, hne⟩ => ⟨⟨hm, hne⟩, ha⟩, fun ⟨⟨hm, hne⟩, ha⟩ => ⟨⟨hm, ha⟩, hne⟩⟩)
    have h2 : cardFin N (fun y => (M y ∧ G.adj x y) ∧ y = w) =
        if M w ∧ G.adj x w then 1 else 0 := by
      by_cases h : M w ∧ G.adj x w
      · simp only [h]
        rw [← cardFin_singleton w]
        exact cardFin_congr (fun y => ⟨fun ⟨_, hy⟩ => hy, fun hy => ⟨hy ▸ h, hy⟩⟩)
      · simp only [h, ite_false]
        rw [← cardFin_false N]
        exact cardFin_congr (fun y => ⟨fun ⟨hxy, hy⟩ => h (hy ▸ hxy), False.elim⟩)
    omega
  have hsum_step : listSum (List.finRange N) (fun x => if M' x then cardFin N (fun y => M y ∧ G.adj x y) else 0) =
      listSum (List.finRange N) (fun x => if M' x then cardFin N (fun y => M' y ∧ G.adj x y) else 0) +
      listSum (List.finRange N) (fun x => if M' x ∧ G.adj x w then 1 else 0) := by
    have hs := listSum_congr (l := List.finRange N)
      (f := fun x => if M' x then cardFin N (fun y => M y ∧ G.adj x y) else 0)
      (g := fun x => (if M' x then cardFin N (fun y => M' y ∧ G.adj x y) else 0) +
        (if M' x ∧ G.adj x w then 1 else 0))
      (fun x _ => by
        by_cases hx : M' x
        · have hx1 := hdisj_self x
          by_cases hxw : G.adj x w
          · simp [hx, hw, hxw, hx1]
          · simp [hx, hxw, hx1]
        · simp [hx])
    rw [hs, listSum_add]
  have hsum_w : listSum (List.finRange N) (fun x => if M' x ∧ G.adj x w then 1 else 0) =
      cardFin N (fun y => M y ∧ G.adj w y) := by
    have h1 := listSum_ite_one_eq_listCard_fin (fun x => M' x ∧ G.adj x w) (List.finRange N)
    change listSum (List.finRange N) (fun x => if M' x ∧ G.adj x w then 1 else 0) =
      cardFin N (fun x => M' x ∧ G.adj x w) at h1
    rw [h1]
    apply cardFin_congr; intro y; constructor
    · rintro ⟨⟨hyM, _⟩, hyw⟩; exact ⟨hyM, G.symm hyw⟩
    · rintro ⟨hyM, hwy⟩
      exact ⟨⟨hyM, fun heq => G.loopless w (heq ▸ hwy)⟩, G.symm hwy⟩
  have hsum_M : listSum (List.finRange N) (fun x => if M x then cardFin N (fun y => M y ∧ G.adj x y) else 0) =
      listSum (List.finRange N) (fun x => if M' x then cardFin N (fun y => M y ∧ G.adj x y) else 0) +
      cardFin N (fun y => M y ∧ G.adj w y) := by
    have hSplit := listSum_split_pred_fin (List.finRange N) M' (fun x => x = w) M
      (fun x => ⟨fun hx => if h : x = w then Or.inr h else Or.inl ⟨hx, h⟩,
        fun h => h.elim (fun h' => h'.1) (fun hx => hx ▸ hw)⟩)
      (fun _ ⟨h1, h2⟩ => h1.2 h2) (fun x => cardFin N (fun y => M y ∧ G.adj x y))
    have hsing := listSum_ite_eq_singleton_fin w (fun x => cardFin N (fun y => M y ∧ G.adj x y))
      (List.finRange N) (List.nodup_finRange N) (List.mem_finRange w)
    rw [hSplit, hsing]
  rw [hsum_M, hsum_step, hsum_w, Nat.two_mul, ← Nat.add_assoc]
  congr 1
  congr 1
  apply listSum_congr; intro x _
  by_cases h : M' x <;> simp [h]

/-- **Sharp General Degree-Constrained Partition Lemma** (arbitrary finite simple graph `SGraph N`,
arbitrary `b : Nat`, degree bound on `T` only, edges allowed between `C1` and `C2`):
Given a partition `C1 ⊔ C2 ⊔ T = Fin N` with `|T| = k` and `d_G(w) ≥ k + 2 * b` for all `w ∈ T`,
there exists a partition `T = M1 ⊔ M2` (empty parts allowed) such that:
- `d_{C1}(w) + d_{M1}(w) ≥ |M1| + b` for every `w ∈ M1`, and
- `d_{C2}(w) + d_{M2}(w) ≥ |M2| + b` for every `w ∈ M2`.
Relies solely on Lean's core foundations (`[propext, Classical.choice, Quot.sound]`). -/
theorem partition_lemma_general (G : SGraph N) {k b : Nat}
    {C1 C2 T : Fin N → Prop}
    (hPart : ∀ v, C1 v ∨ C2 v ∨ T v)
    (hDisj12 : ∀ v, ¬ (C1 v ∧ C2 v))
    (hDisj1T : ∀ v, ¬ (C1 v ∧ T v))
    (hDisj2T : ∀ v, ¬ (C2 v ∧ T v))
    (hTcard : cardFin N T = k)
    (hdegT : ∀ w, T w → k + 2 * b ≤ cardFin N (fun u => G.adj w u)) :
    ∃ M1 M2 : Fin N → Prop,
      (∀ v, M1 v → T v) ∧
      (∀ v, M2 v → T v) ∧
      (∀ v, T v ↔ M1 v ∨ M2 v) ∧
      (∀ v, ¬ (M1 v ∧ M2 v)) ∧
      (∀ w, M1 w → cardFin N M1 + b ≤
        cardFin N (fun u => C1 u ∧ G.adj w u) + cardFin N (fun u => M1 u ∧ G.adj w u)) ∧
      (∀ w, M2 w → cardFin N M2 + b ≤
        cardFin N (fun u => C2 u ∧ G.adj w u) + cardFin N (fun u => M2 u ∧ G.adj w u)) := by
  let dC1 : Fin N → Nat := fun w => cardFin N (fun u => C1 u ∧ G.adj w u)
  let dC2 : Fin N → Nat := fun w => cardFin N (fun u => C2 u ∧ G.adj w u)
  let sumD : (Fin N → Prop) → (Fin N → Nat) → Nat := fun S f =>
    listSum (List.finRange N) (fun x => if S x then f x else 0)
  let psi : (Fin N → Prop) → Nat := fun M1 =>
    let M1T : Fin N → Prop := fun x => T x ∧ M1 x
    let M2T : Fin N → Prop := fun x => T x ∧ ¬ M1 x
    let m1 := cardFin N M1T
    let m2 := cardFin N M2T
    2 * sumD M1T dC1 + G.doubleEdges M1T +
    2 * sumD M2T dC2 + G.doubleEdges M2T +
    (k * k - (m1 * (m1 - 1) + m2 * (m2 - 1)))
  have hpsi_ext : ∀ P Q : Fin N → Prop, (∀ x, P x ↔ Q x) → psi P = psi Q := by
    intro P Q hPQ
    have hPT : ∀ x, (T x ∧ P x) ↔ (T x ∧ Q x) := fun x =>
      ⟨fun ⟨ht, hp⟩ => ⟨ht, (hPQ x).mp hp⟩, fun ⟨ht, hq⟩ => ⟨ht, (hPQ x).mpr hq⟩⟩
    have hQT : ∀ x, (T x ∧ ¬ P x) ↔ (T x ∧ ¬ Q x) := fun x =>
      ⟨fun ⟨ht, hp⟩ => ⟨ht, fun hq => hp ((hPQ x).mpr hq)⟩,
       fun ⟨ht, hq⟩ => ⟨ht, fun hp => hq ((hPQ x).mp hp)⟩⟩
    have hm1 := cardFin_congr hPT
    have hm2 := cardFin_congr hQT
    have hs1 : sumD (fun x => T x ∧ P x) dC1 = sumD (fun x => T x ∧ Q x) dC1 :=
      listSum_congr (fun x _ => by
        by_cases h : T x ∧ P x
        · have h' := (hPT x).mp h; simp [h, h']
        · have h' : ¬ (T x ∧ Q x) := fun hq => h ((hPT x).mpr hq); simp [h, h'])
    have hs2 : sumD (fun x => T x ∧ ¬ P x) dC2 = sumD (fun x => T x ∧ ¬ Q x) dC2 :=
      listSum_congr (fun x _ => by
        by_cases h : T x ∧ ¬ P x
        · have h' := (hQT x).mp h; simp [h, h']
        · have h' : ¬ (T x ∧ ¬ Q x) := fun hq => h ((hQT x).mpr hq); simp [h, h'])
    have he1 := G.doubleEdges_congr hPT
    have he2 := G.doubleEdges_congr hQT
    dsimp only [psi]; rw [hm1, hm2, hs1, hs2, he1, he2]
  rcases exists_max_subset_fin (List.finRange N) psi hpsi_ext with ⟨M0, _, hM0_max⟩
  let M1 : Fin N → Prop := fun x => T x ∧ M0 x
  let M2 : Fin N → Prop := fun x => T x ∧ ¬ M0 x
  have hM1_sub : ∀ v, M1 v → T v := fun _ h => h.1
  have hM2_sub : ∀ v, M2 v → T v := fun _ h => h.1
  have hM_part : ∀ v, T v ↔ M1 v ∨ M2 v := fun v =>
    ⟨fun hv => if h : M0 v then Or.inl ⟨hv, h⟩ else Or.inr ⟨hv, h⟩, fun h => h.elim (fun h1 => h1.1) (fun h2 => h2.1)⟩
  have hM_disj : ∀ v, ¬ (M1 v ∧ M2 v) := fun _ ⟨⟨_, hm⟩, ⟨_, hnm⟩⟩ => hnm hm
  have hm_sum : cardFin N M1 + cardFin N M2 = k := by
    have hc := cardFin_add_compl T M0
    change cardFin N M1 + cardFin N M2 = cardFin N T at hc; omega
  have hdeg_split : ∀ w, T w →
      dC1 w + cardFin N (fun u => M1 u ∧ G.adj w u) +
      (dC2 w + cardFin N (fun u => M2 u ∧ G.adj w u)) = cardFin N (fun u => G.adj w u) := by
    intro w _
    have hc1 : cardFin N (fun u => M1 u ∧ G.adj w u) + cardFin N (fun u => M2 u ∧ G.adj w u) =
        cardFin N (fun u => T u ∧ G.adj w u) := by
      have hu := cardFin_union_disjoint (P := fun u => M1 u ∧ G.adj w u)
        (Q := fun u => M2 u ∧ G.adj w u) (fun u ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ => hM_disj u ⟨h1, h2⟩)
      have hc : cardFin N (fun u => (M1 u ∧ G.adj w u) ∨ (M2 u ∧ G.adj w u)) =
          cardFin N (fun u => T u ∧ G.adj w u) := by
        apply cardFin_congr; intro u; constructor
        · rintro (⟨h1, ha⟩ | ⟨h2, ha⟩)
          · exact ⟨(hM_part u).mpr (Or.inl h1), ha⟩
          · exact ⟨(hM_part u).mpr (Or.inr h2), ha⟩
        · rintro ⟨hT, ha⟩
          rcases (hM_part u).mp hT with h1 | h2
          · exact Or.inl ⟨h1, ha⟩
          · exact Or.inr ⟨h2, ha⟩
      omega
    have hu1 := cardFin_union_disjoint (P := fun u => C1 u ∧ G.adj w u) (Q := fun u => C2 u ∧ G.adj w u)
      (fun u ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ => hDisj12 u ⟨h1, h2⟩)
    have hu2 := cardFin_union_disjoint
      (P := fun u => (C1 u ∧ G.adj w u) ∨ (C2 u ∧ G.adj w u)) (Q := fun u => T u ∧ G.adj w u)
      (by rintro u ⟨⟨h1, _⟩ | ⟨h2, _⟩, ⟨ht, _⟩⟩; exact hDisj1T u ⟨h1, ht⟩; exact hDisj2T u ⟨h2, ht⟩)
    have hGdeg : cardFin N (fun u => ((C1 u ∧ G.adj w u) ∨ (C2 u ∧ G.adj w u)) ∨ (T u ∧ G.adj w u)) =
        cardFin N (fun u => G.adj w u) := by
      apply cardFin_congr; intro u; constructor
      · rintro ((⟨_, ha⟩ | ⟨_, ha⟩) | ⟨_, ha⟩) <;> exact ha
      · intro ha
        rcases hPart u with h1 | h2 | h3
        · exact Or.inl (Or.inl ⟨h1, ha⟩)
        · exact Or.inl (Or.inr ⟨h2, ha⟩)
        · exact Or.inr ⟨h3, ha⟩
    dsimp only [dC1, dC2]; omega
  have hm_sq_bound : ∀ p q : Nat, p + q = k → p * (p - 1) + q * (q - 1) ≤ k * k := by
    intro p q hpq
    have h1 : p * (p - 1) ≤ p * p := Nat.mul_le_mul_left p (Nat.sub_le p 1)
    have h2 : q * (q - 1) ≤ q * q := Nat.mul_le_mul_left q (Nat.sub_le q 1)
    have h3 : p * p + q * q ≤ (p + q) * (p + q) := by
      rw [Nat.left_distrib, Nat.right_distrib, Nat.right_distrib]; omega
    rw [hpq] at h3; omega
  have hmove_step : ∀ {P1 P2 : Fin N → Prop} {DC1 DC2 : Fin N → Nat}
      (hP1T : ∀ v, P1 v → T v)
      (hP_disj : ∀ v, ¬ (P1 v ∧ P2 v))
      (hmax : ∀ w, P1 w →
        2 * sumD (fun x => P1 x ∧ x ≠ w) DC1 + G.doubleEdges (fun x => P1 x ∧ x ≠ w) +
        2 * sumD (fun x => P2 x ∨ x = w) DC2 + G.doubleEdges (fun x => P2 x ∨ x = w) +
        (k * k - ((cardFin N P1 - 1) * (cardFin N P1 - 2) + (cardFin N P2 + 1) * cardFin N P2)) ≤
        2 * sumD P1 DC1 + G.doubleEdges P1 +
        2 * sumD P2 DC2 + G.doubleEdges P2 +
        (k * k - (cardFin N P1 * (cardFin N P1 - 1) + cardFin N P2 * (cardFin N P2 - 1))))
      (hdeg_sum : ∀ w, T w → k + 2 * b ≤ DC1 w + cardFin N (fun u => P1 u ∧ G.adj w u) +
        (DC2 w + cardFin N (fun u => P2 u ∧ G.adj w u)))
      (hcard_sum : cardFin N P1 + cardFin N P2 = k),
      ∀ w, P1 w → cardFin N P1 + b ≤ DC1 w + cardFin N (fun u => P1 u ∧ G.adj w u) := by
    intro P1 P2 DC1 DC2 hP1T hP_disj hmax hdeg_sum hcard_sum w hw
    exact Classical.byContradiction fun hlt => by
      have hm1_pos : 1 ≤ cardFin N P1 := cardFin_pos_iff.mpr ⟨w, hw⟩
      have hsumD_del : sumD (fun x => P1 x ∧ x ≠ w) DC1 + DC1 w = sumD P1 DC1 := by
        have hSplit := @listSum_split_pred_fin N (List.finRange N)
          (fun x => P1 x ∧ x ≠ w) (fun x => x = w) P1
          (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _)
          (fun x => ⟨fun hx => if h : x = w then Or.inr h else Or.inl ⟨hx, h⟩,
            fun h => h.elim (fun h' => h'.1) (fun hx => hx ▸ hw)⟩)
          (fun _ ⟨h1, h2⟩ => h1.2 h2) DC1
        have hsing := @listSum_ite_eq_singleton_fin N w DC1 (fun _ => Classical.propDecidable _)
          (List.finRange N) (List.nodup_finRange N) (List.mem_finRange w)
        dsimp only [sumD]; rw [hSplit, hsing]
      have hsumD_add : sumD (fun x => P2 x ∨ x = w) DC2 = sumD P2 DC2 + DC2 w := by
        have hnP2 : ¬ P2 w := fun hp2 => hP_disj w ⟨hw, hp2⟩
        have hSplit := @listSum_split_pred_fin N (List.finRange N)
          P2 (fun x => x = w) (fun x => P2 x ∨ x = w)
          (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _)
          (fun _ => Iff.rfl) (fun _ ⟨h2, hx⟩ => hnP2 (hx ▸ h2)) DC2
        have hsing := @listSum_ite_eq_singleton_fin N w DC2 (fun _ => Classical.propDecidable _)
          (List.finRange N) (List.nodup_finRange N) (List.mem_finRange w)
        dsimp only [sumD]; rw [hSplit, hsing]
      have htwice1 := G.twiceEdges_remove P1 w hw
      have htwice2 : G.doubleEdges (fun x => P2 x ∨ x = w) =
          G.doubleEdges P2 + 2 * cardFin N (fun u => P2 u ∧ G.adj w u) := by
        let P2' : Fin N → Prop := fun x => P2 x ∨ x = w
        have hrem := G.twiceEdges_remove P2' w (Or.inr rfl)
        have hce : G.doubleEdges P2 = G.doubleEdges (fun x => P2' x ∧ x ≠ w) :=
          G.doubleEdges_congr fun x =>
            ⟨fun hx => ⟨Or.inl hx, fun heq => hP_disj w ⟨hw, heq ▸ hx⟩⟩,
             fun ⟨hx, hne⟩ => hx.elim id (fun heq => False.elim (hne heq))⟩
        have hcw : cardFin N (fun y => P2' y ∧ G.adj w y) = cardFin N (fun y => P2 y ∧ G.adj w y) :=
          cardFin_congr fun y =>
            ⟨fun ⟨hy, ha⟩ => hy.elim (fun h => ⟨h, ha⟩) (fun heq => False.elim (G.loopless _ (heq ▸ ha))),
             fun ⟨hy, ha⟩ => ⟨Or.inl hy, ha⟩⟩
        change G.doubleEdges P2' = G.doubleEdges P2 + 2 * cardFin N (fun u => P2 u ∧ G.adj w u)
        rw [← hrem, hce, hcw]
      have hpen1 : (cardFin N P1 - 1) * (cardFin N P1 - 2) + 2 * (cardFin N P1 - 1) =
          cardFin N P1 * (cardFin N P1 - 1) := by
        cases h : cardFin N P1 with
        | zero => omega
        | succ a =>
          cases a with
          | zero => simp
          | succ c =>
            rw [show c + 1 + 1 - 1 = c + 1 by omega, show c + 1 + 1 - 2 = c by omega]
            simp only [Nat.add_mul, Nat.mul_add]; omega
      have hpen2 : (cardFin N P2 + 1) * cardFin N P2 =
          cardFin N P2 * (cardFin N P2 - 1) + 2 * cardFin N P2 := by
        cases h : cardFin N P2 with
        | zero => simp
        | succ c =>
          rw [show c + 1 - 1 = c by omega]
          simp only [Nat.add_mul, Nat.mul_add]; omega
      have hb1 := hm_sq_bound (cardFin N P1) (cardFin N P2) hcard_sum
      have hb2 : (cardFin N P1 - 1) * (cardFin N P1 - 2) + (cardFin N P2 + 1) * cardFin N P2 ≤ k * k := by
        have hraw := hm_sq_bound (cardFin N P1 - 1) (cardFin N P2 + 1) (by omega)
        simpa [show cardFin N P1 - 1 - 1 = cardFin N P1 - 2 by omega,
               show cardFin N P2 + 1 - 1 = cardFin N P2 by omega] using hraw
      have hmx := hmax w hw
      have hdeg := hdeg_sum w (hP1T w hw)
      omega
  have h1 : ∀ w, M1 w → cardFin N M1 + b ≤ dC1 w + cardFin N (fun u => M1 u ∧ G.adj w u) := by
    apply @hmove_step M1 M2 dC1 dC2 hM1_sub hM_disj
    · intro w hw
      let M0' : Fin N → Prop := fun x => M0 x ∧ x ≠ w
      have hm_le := hM0_max M0' (fun _ _ => List.mem_finRange _)
      have heq1 : ∀ x, (T x ∧ M0' x) ↔ (M1 x ∧ x ≠ w) := fun x => by simp [M1, M0', and_assoc]
      have heq2 : ∀ x, (T x ∧ ¬ M0' x) ↔ (M2 x ∨ x = w) := fun x => by
        constructor
        · rintro ⟨ht, hn⟩; by_cases hx : x = w; exact Or.inr hx; exact Or.inl ⟨ht, fun hm => hn ⟨hm, hx⟩⟩
        · rintro (⟨ht, hnm⟩ | rfl); exact ⟨ht, fun ⟨hm, _⟩ => hnm hm⟩; exact ⟨hw.1, fun ⟨_, hne⟩ => hne rfl⟩
      have hM1'_card : cardFin N (fun x => T x ∧ M0' x) = cardFin N M1 - 1 := by
        have hc1 := cardFin_congr heq1
        have hc2 := cardFin_add_compl M1 (fun x => x = w)
        have hc3 : cardFin N (fun x => M1 x ∧ x = w) = 1 := by
          rw [← cardFin_singleton w]
          exact cardFin_congr (fun x => ⟨fun ⟨_, e⟩ => e, fun e => ⟨e ▸ hw, e⟩⟩)
        change cardFin N (fun x => M1 x ∧ x = w) + cardFin N (fun x => M1 x ∧ x ≠ w) = cardFin N M1 at hc2
        omega
      have hM2'_card : cardFin N (fun x => T x ∧ ¬ M0' x) = cardFin N M2 + 1 := by
        have hc1 := cardFin_congr heq2
        have hu := cardFin_union_disjoint (P := M2) (Q := fun x => x = w)
          (fun _ ⟨h2, hx⟩ => hM_disj w ⟨hw, hx ▸ h2⟩)
        rw [cardFin_singleton] at hu; omega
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
      have he1 := G.doubleEdges_congr heq1
      have he2 := G.doubleEdges_congr heq2
      change psi M0' ≤
          2 * sumD M1 dC1 + G.doubleEdges M1 +
          2 * sumD M2 dC2 + G.doubleEdges M2 +
          (k * k - (cardFin N M1 * (cardFin N M1 - 1) + cardFin N M2 * (cardFin N M2 - 1))) at hm_le
      dsimp only [psi] at hm_le
      rw [hM1'_card, hM2'_card, hs1, hs2, he1, he2,
        show cardFin N M1 - 1 - 1 = cardFin N M1 - 2 by omega,
        show cardFin N M2 + 1 - 1 = cardFin N M2 by omega] at hm_le
      exact hm_le
    · intro w hwT; have := hdeg_split w hwT; have := hdegT w hwT; omega
    · exact hm_sum
  have h2 : ∀ w, M2 w → cardFin N M2 + b ≤ dC2 w + cardFin N (fun u => M2 u ∧ G.adj w u) := by
    apply @hmove_step M2 M1 dC2 dC1 hM2_sub (fun v ⟨h2, h1⟩ => hM_disj v ⟨h1, h2⟩)
    · intro w hw
      let M0' : Fin N → Prop := fun x => M0 x ∨ x = w
      have hm_le := hM0_max M0' (fun _ _ => List.mem_finRange _)
      have heq1 : ∀ x, (T x ∧ ¬ M0' x) ↔ (M2 x ∧ x ≠ w) := fun x =>
        ⟨fun ⟨ht, hn⟩ => ⟨⟨ht, fun hm => hn (Or.inl hm)⟩, fun rfl => hn (Or.inr rfl)⟩,
         fun ⟨⟨ht, hnm⟩, hne⟩ => ⟨ht, fun h => h.elim hnm hne⟩⟩
      have heq2 : ∀ x, (T x ∧ M0' x) ↔ (M1 x ∨ x = w) := fun x => by
        constructor
        · rintro ⟨ht, hm | rfl⟩
          · exact Or.inl ⟨ht, hm⟩
          · exact Or.inr rfl
        · rintro (⟨ht, hm⟩ | rfl)
          · exact ⟨ht, Or.inl hm⟩
          · exact ⟨hw.1, Or.inr rfl⟩
      have hM2'_card : cardFin N (fun x => T x ∧ ¬ M0' x) = cardFin N M2 - 1 := by
        have hc1 := cardFin_congr heq1
        have hc2 := cardFin_add_compl M2 (fun x => x = w)
        have hc3 : cardFin N (fun x => M2 x ∧ x = w) = 1 := by
          rw [← cardFin_singleton w]
          exact cardFin_congr (fun x => ⟨fun ⟨_, e⟩ => e, fun e => ⟨e ▸ hw, e⟩⟩)
        change cardFin N (fun x => M2 x ∧ x = w) + cardFin N (fun x => M2 x ∧ x ≠ w) = cardFin N M2 at hc2
        omega
      have hM1'_card : cardFin N (fun x => T x ∧ M0' x) = cardFin N M1 + 1 := by
        have hc1 := cardFin_congr heq2
        have hu := cardFin_union_disjoint (P := M1) (Q := fun x => x = w)
          (fun _ ⟨h1, hx⟩ => hM_disj w ⟨hx ▸ h1, hw⟩)
        rw [cardFin_singleton] at hu; omega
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
      have he1 := G.doubleEdges_congr heq2
      have he2 := G.doubleEdges_congr heq1
      change psi M0' ≤
          2 * sumD M1 dC1 + G.doubleEdges M1 +
          2 * sumD M2 dC2 + G.doubleEdges M2 +
          (k * k - (cardFin N M1 * (cardFin N M1 - 1) + cardFin N M2 * (cardFin N M2 - 1))) at hm_le
      dsimp only [psi] at hm_le
      rw [hM1'_card, hM2'_card, hs1, hs2, he1, he2,
        show cardFin N M2 - 1 - 1 = cardFin N M2 - 2 by omega,
        show cardFin N M1 + 1 - 1 = cardFin N M1 by omega,
        Nat.add_comm (cardFin N M1 * (cardFin N M1 - 1))] at hm_le
      omega
    · intro w hwT; have := hdeg_split w hwT; have := hdegT w hwT; omega
    · omega
  exact ⟨M1, M2, hM1_sub, hM2_sub, hM_part, hM_disj, h1, h2⟩

/-- **Sharpness of the `k + 2 * b` Threshold**:
For every `k ≥ 1` and `b ≥ 0`, there is a simple graph on `k + 2 * b` vertices partitioned into
`C1 ⊔ C2 ⊔ T` with `|T| = k`, `E(C1, C2) = ∅`, and `d_G(w) = k + 2 * b - 1` for every `w ∈ T`,
such that NO partition `T = M1 ⊔ M2` satisfies `d_{C_i}(w) + d_{M_i}(w) ≥ |M_i| + b` on both sides. -/
theorem partition_lemma_sharp (k b : Nat) (hk : 1 ≤ k) :
    ∃ (G : SGraph (k + 2 * b)) (C1 C2 T : Fin (k + 2 * b) → Prop),
      (∀ v, C1 v ∨ C2 v ∨ T v) ∧
      (∀ v, ¬ (C1 v ∧ C2 v)) ∧
      (∀ v, ¬ (C1 v ∧ T v)) ∧
      (∀ v, ¬ (C2 v ∧ T v)) ∧
      (∀ u v, C1 u → C2 v → ¬ G.adj u v) ∧
      cardFin (k + 2 * b) T = k ∧
      (∀ w, T w → cardFin (k + 2 * b) (fun u => G.adj w u) = k + 2 * b - 1) ∧
      ∀ M1 M2 : Fin (k + 2 * b) → Prop,
        (∀ v, T v ↔ M1 v ∨ M2 v) → (∀ v, ¬ (M1 v ∧ M2 v)) →
        (∃ w, M1 w ∧ cardFin (k + 2 * b) (fun u => C1 u ∧ G.adj w u) +
            cardFin (k + 2 * b) (fun u => M1 u ∧ G.adj w u) < cardFin (k + 2 * b) M1 + b) ∨
        (∃ w, M2 w ∧ cardFin (k + 2 * b) (fun u => C2 u ∧ G.adj w u) +
            cardFin (k + 2 * b) (fun u => M2 u ∧ G.adj w u) < cardFin (k + 2 * b) M2 + b) := by
  let G : SGraph (k + 2 * b) := {
    adj := fun u v => u ≠ v ∧ (u.1 < k ∨ v.1 < k)
    symm := fun h => ⟨h.1.symm, h.2.symm⟩
    loopless := fun _ h => h.1 rfl
  }
  let T : Fin (k + 2 * b) → Prop := fun v => v.1 < k
  let C1 : Fin (k + 2 * b) → Prop := fun v => k ≤ v.1 ∧ v.1 < k + b
  let C2 : Fin (k + 2 * b) → Prop := fun v => k + b ≤ v.1
  have hTcard : cardFin (k + 2 * b) T = k := by
    have hle1 : cardFin (k + 2 * b) T ≤ k :=
      Nat.le_trans (cardFin_le_of_inj (fun x : Fin (k + 2 * b) => if h : x.1 < k then ⟨x.1, h⟩ else ⟨0, by omega⟩)
        T (fun _ => True) (fun _ _ => trivial)
        (fun x hx y hy heq => by
          dsimp only [T] at hx hy
          simp only [hx, hy, dite_true] at heq
          exact Fin.ext (congrArg (@Fin.val k) heq)))
        (Nat.le_of_eq (cardFin_true k))
    have hle2 : k ≤ cardFin (k + 2 * b) T :=
      Nat.le_trans (Nat.le_of_eq (cardFin_true k).symm)
        (cardFin_le_of_inj (fun i : Fin k => (⟨i.1, by omega⟩ : Fin (k + 2 * b))) (fun _ => True) T
          (fun i _ => i.2)
          (fun i _ j _ heq => Fin.ext (congrArg (@Fin.val (k + 2 * b)) heq)))
    omega
  have hC1card : cardFin (k + 2 * b) C1 = b := by
    by_cases hb0 : b = 0
    · subst hb0; exact cardFin_eq_zero_iff.mpr (fun v ⟨h1, h2⟩ => by omega)
    · have hle1 : cardFin (k + 2 * b) C1 ≤ b :=
        Nat.le_trans (cardFin_le_of_inj
          (fun x : Fin (k + 2 * b) => if h : k ≤ x.1 ∧ x.1 < k + b then ⟨x.1 - k, by omega⟩ else ⟨0, by omega⟩)
          C1 (fun _ => True) (fun _ _ => trivial)
          (fun x hx y hy heq => by
            dsimp only [C1] at hx hy
            simp only [hx, hy, and_self, dite_true] at heq
            have hv := congrArg (@Fin.val b) heq
            dsimp only at hv
            exact Fin.ext (by omega)))
          (Nat.le_of_eq (cardFin_true b))
      have hle2 : b ≤ cardFin (k + 2 * b) C1 :=
        Nat.le_trans (Nat.le_of_eq (cardFin_true b).symm)
          (cardFin_le_of_inj (fun i : Fin b => (⟨k + i.1, by omega⟩ : Fin (k + 2 * b))) (fun _ => True) C1
            (fun i _ => by have := i.2; dsimp only [C1]; omega)
            (fun i _ j _ heq => Fin.ext (by have := congrArg (@Fin.val (k + 2 * b)) heq; dsimp only at this; omega)))
      omega
  have hC2card : cardFin (k + 2 * b) C2 = b := by
    by_cases hb0 : b = 0
    · subst hb0; exact cardFin_eq_zero_iff.mpr (fun v hv => by have := v.2; omega)
    · have hle1 : cardFin (k + 2 * b) C2 ≤ b :=
        Nat.le_trans (cardFin_le_of_inj
          (fun x : Fin (k + 2 * b) => if h : k + b ≤ x.1 then ⟨x.1 - (k + b), by omega⟩ else ⟨0, by omega⟩)
          C2 (fun _ => True) (fun _ _ => trivial)
          (fun x hx y hy heq => by
            dsimp only [C2] at hx hy
            simp only [hx, hy, dite_true] at heq
            have hv := congrArg Fin.val heq; dsimp only at hv
            exact Fin.ext (by omega)))
          (Nat.le_of_eq (cardFin_true b))
      have hle2 : b ≤ cardFin (k + 2 * b) C2 :=
        Nat.le_trans (Nat.le_of_eq (cardFin_true b).symm)
          (cardFin_le_of_inj (fun i : Fin b => (⟨k + b + i.1, by omega⟩ : Fin (k + 2 * b))) (fun _ => True) C2
            (fun i _ => by dsimp only [C2]; omega)
            (fun i _ j _ heq => Fin.ext (by have := congrArg (@Fin.val (k + 2 * b)) heq; dsimp only at this; omega)))
      omega
  refine ⟨G, C1, C2, T,
    fun v => by by_cases h1 : v.1 < k; exact Or.inr (Or.inr h1); by_cases h2 : v.1 < k + b; exact Or.inl ⟨by omega, h2⟩; exact Or.inr (Or.inl (by omega)),
    fun _ ⟨⟨_, h2⟩, h3⟩ => by omega,
    fun _ ⟨⟨h1, _⟩, h3⟩ => by omega,
    fun _ ⟨h1, h3⟩ => by omega,
    fun u v hu hv hadj => by rcases hadj.2 with h | h <;> dsimp only [C1, C2] at hu hv <;> omega,
    hTcard, ?_, ?_⟩
  · intro w hw
    have hsp := cardFin_add_compl (fun _ : Fin (k + 2 * b) => True) (fun u => u = w)
    rw [cardFin_true (k + 2 * b)] at hsp
    have h1 : cardFin (k + 2 * b) (fun u => True ∧ u = w) = 1 := by
      rw [← cardFin_singleton w]; exact cardFin_congr (fun _ => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩)
    have h2 : cardFin (k + 2 * b) (fun u => True ∧ ¬ (u = w)) = cardFin (k + 2 * b) (fun u => G.adj w u) :=
      cardFin_congr (fun u => ⟨fun ⟨_, hne⟩ => ⟨fun e => hne e.symm, Or.inl hw⟩, fun ⟨hne, _⟩ => ⟨trivial, fun e => hne e.symm⟩⟩)
    omega
  · intro M1 M2 hpart _
    let w0 : Fin (k + 2 * b) := ⟨0, by omega⟩
    have hw0T : T w0 := by dsimp only [T, w0]; omega
    rcases (hpart w0).mp hw0T with hw1 | hw2
    · refine Or.inl ⟨w0, hw1, ?_⟩
      have hdC1 : cardFin (k + 2 * b) (fun u => C1 u ∧ G.adj w0 u) = b :=
        (cardFin_congr (fun u => ⟨fun h => h.1, fun hu => ⟨hu, ⟨fun e => by subst e; dsimp only [C1, w0] at hu; omega, Or.inl hw0T⟩⟩⟩)).trans hC1card
      have hdM1 : cardFin (k + 2 * b) (fun u => M1 u ∧ G.adj w0 u) = cardFin (k + 2 * b) M1 - 1 := by
        have hsp := cardFin_add_compl M1 (fun u => u = w0)
        have h1 : cardFin (k + 2 * b) (fun u => M1 u ∧ u = w0) = 1 := by
          rw [← cardFin_singleton w0]; exact cardFin_congr (fun _ => ⟨fun h => h.2, fun e => ⟨e ▸ hw1, e⟩⟩)
        have h2 : cardFin (k + 2 * b) (fun u => M1 u ∧ ¬ (u = w0)) = cardFin (k + 2 * b) (fun u => M1 u ∧ G.adj w0 u) :=
          cardFin_congr (fun u => ⟨fun ⟨hm, hne⟩ => ⟨hm, ⟨fun e => hne e.symm, Or.inl hw0T⟩⟩,
            fun ⟨hm, hne, _⟩ => ⟨hm, fun e => hne e.symm⟩⟩)
        have hpos : 1 ≤ cardFin (k + 2 * b) M1 := cardFin_pos_iff.mpr ⟨w0, hw1⟩
        omega
      have hpos : 1 ≤ cardFin (k + 2 * b) M1 := cardFin_pos_iff.mpr ⟨w0, hw1⟩
      omega
    · refine Or.inr ⟨w0, hw2, ?_⟩
      have hdC2 : cardFin (k + 2 * b) (fun u => C2 u ∧ G.adj w0 u) = b :=
        (cardFin_congr (fun u => ⟨fun h => h.1, fun hu => ⟨hu, ⟨fun e => by subst e; dsimp only [C2, w0] at hu; omega, Or.inl hw0T⟩⟩⟩)).trans hC2card
      have hdM2 : cardFin (k + 2 * b) (fun u => M2 u ∧ G.adj w0 u) = cardFin (k + 2 * b) M2 - 1 := by
        have hsp := cardFin_add_compl M2 (fun u => u = w0)
        have h1 : cardFin (k + 2 * b) (fun u => M2 u ∧ u = w0) = 1 := by
          rw [← cardFin_singleton w0]; exact cardFin_congr (fun _ => ⟨fun h => h.2, fun e => ⟨e ▸ hw2, e⟩⟩)
        have h2 : cardFin (k + 2 * b) (fun u => M2 u ∧ ¬ (u = w0)) = cardFin (k + 2 * b) (fun u => M2 u ∧ G.adj w0 u) :=
          cardFin_congr (fun u => ⟨fun ⟨hm, hne⟩ => ⟨hm, ⟨fun e => hne e.symm, Or.inl hw0T⟩⟩,
            fun ⟨hm, hne, _⟩ => ⟨hm, fun e => hne e.symm⟩⟩)
        have hpos : 1 ≤ cardFin (k + 2 * b) M2 := cardFin_pos_iff.mpr ⟨w0, hw2⟩
        omega
      have hpos : 1 ≤ cardFin (k + 2 * b) M2 := cardFin_pos_iff.mpr ⟨w0, hw2⟩
      omega

end GeneralPartition
end SGraph

/-! ### Part 2: `K_{n,n} - ab` Shortest Nonconformal Cycle Length `= 2n - 2` (`n ≥ 4`) -/

namespace BipGraph

section KnMinusEdge

/-- The complete bipartite graph `K_{n,n}` minus the single cross-edge `(0, 0)`. -/
def knMinusEdge (n : Nat) : BipGraph n where
  adjAB a b := ¬ (a.1 = 0 ∧ b.1 = 0)

private theorem knMinusEdge_pm_of_balanced (n : Nat) (R : V n → Prop) (r : Nat) (hr2 : 2 ≤ r)
    (hRA : cardFin n (fun a => R (.inl a)) = r)
    (hRB : cardFin n (fun b => R (.inr b)) = r) :
    (knMinusEdge n).HasPerfectMatchingOut R := by
  let lA : List (Fin n) := listOfPred (List.finRange n) (fun a => R (.inl a))
  let lB : List (Fin n) := listOfPred (List.finRange n) (fun b => R (.inr b))
  have hlA_nd : lA.Nodup := nodup_listOfPred (List.nodup_finRange n) _
  have hlB_nd : lB.Nodup := nodup_listOfPred (List.nodup_finRange n) _
  have hlA_len : lA.length = r := by dsimp only [lA]; rw [length_listOfPred]; exact hRA
  have hlB_len : lB.length = r := by dsimp only [lB]; rw [length_listOfPred]; exact hRB
  have hlA_mem : ∀ a, a ∈ lA ↔ R (.inl a) := fun a => by
    dsimp only [lA]; rw [mem_listOfPred]; exact ⟨fun h => h.2, fun h => ⟨List.mem_finRange a, h⟩⟩
  have hlB_mem : ∀ b, b ∈ lB ↔ R (.inr b) := fun b => by
    dsimp only [lB]; rw [mem_listOfPred]; exact ⟨fun h => h.2, fun h => ⟨List.mem_finRange b, h⟩⟩
  have hex_idxA : ∀ a, R (.inl a) → ∃ i : Fin r, lA[i.1]'(by omega) = a := fun a ha => by
    rcases List.mem_iff_getElem.mp ((hlA_mem a).mpr ha) with ⟨i, hi, heq⟩
    exact ⟨⟨i, by omega⟩, heq⟩
  have hex_idxB : ∀ b, R (.inr b) → ∃ j : Fin r, lB[j.1]'(by omega) = b := fun b hb => by
    rcases List.mem_iff_getElem.mp ((hlB_mem b).mpr hb) with ⟨j, hj, heq⟩
    exact ⟨⟨j, by omega⟩, heq⟩
  let shift : Nat :=
    if ∃ i : Fin r, (lA[i.1]'(by omega)).1 = 0 ∧ (lB[i.1]'(by omega)).1 = 0 then 1 else 0
  have hshift_lt : shift < r := by dsimp only [shift]; split <;> omega
  let mateFn : Fin n → Fin n := fun a =>
    if ha : R (.inl a) then
      let i := Classical.choose (hex_idxA a ha)
      lB[(i.1 + shift) % r]'(by have := Nat.mod_lt (i.1 + shift) (by omega : 0 < r); omega)
    else a
  have hmod_inj : ∀ i j : Fin r, (i.1 + shift) % r = (j.1 + shift) % r → i = j := by
    intro i j heq
    apply Fin.ext
    have hi := i.2; have hj := j.2
    by_cases h1 : i.1 + shift < r <;> by_cases h2 : j.1 + shift < r
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq; omega
    · rw [Nat.mod_eq_of_lt h1, show (j.1 + shift) % r = j.1 + shift - r by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]] at heq; omega
    · rw [Nat.mod_eq_of_lt h2, show (i.1 + shift) % r = i.1 + shift - r by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]] at heq; omega
    · rw [show (i.1 + shift) % r = i.1 + shift - r by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)],
          show (j.1 + shift) % r = j.1 + shift - r by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]] at heq; omega
  refine ⟨{
    mate := mateFn
    adj := fun a ha => by
      let i := Classical.choose (hex_idxA a ha)
      have hi_mod : (i.1 + shift) % r < lB.length := by
        have := Nat.mod_lt (i.1 + shift) (by omega : 0 < r); omega
      have hm : mateFn a = lB[(i.1 + shift) % r]'hi_mod := by simp [mateFn, ha, i]
      rw [hm]
      refine ⟨(hlB_mem _).mp (List.getElem_mem _), ?_⟩
      intro ⟨ha0, hb0⟩
      have hi_eq : lA[i.1]'(by omega) = a := Classical.choose_spec (hex_idxA a ha)
      by_cases hbad : ∃ i0 : Fin r, (lA[i0.1]'(by omega)).1 = 0 ∧ (lB[i0.1]'(by omega)).1 = 0
      · have hs1 : shift = 1 := by simp [shift, hbad]
        rcases hbad with ⟨i0, hi0A, hi0B⟩
        have hi_eq_i0 : i = i0 := by
          have heqA : lA[i.1]'(by omega) = lA[i0.1]'(by omega) := Fin.ext (by rw [hi_eq]; omega)
          exact Fin.ext (nodup_getElem_inj' hlA_nd (by omega) (by omega) heqA)
        have hidx_ne : (i.1 + shift) % r ≠ i0.1 := by
          rw [hi_eq_i0, hs1]
          have hlt := i0.2
          by_cases htop : i0.1 + 1 < r
          · rw [Nat.mod_eq_of_lt htop]; omega
          · rw [show i0.1 + 1 = r by omega, Nat.mod_self]; omega
        have heqB : lB[(i.1 + shift) % r]'hi_mod = lB[i0.1]'(by omega) :=
          Fin.ext (by exact hb0.trans hi0B.symm)
        exact hidx_ne (nodup_getElem_inj' hlB_nd hi_mod (by omega) heqB)
      · have hs0 : shift = 0 := by simp [shift, hbad]
        have hmod0 : (i.1 + shift) % r = i.1 := by rw [hs0, Nat.add_zero, Nat.mod_eq_of_lt i.2]
        have hb0' : (lB[i.1]'(by omega)).1 = 0 := by
          have hget : lB[(i.1 + shift) % r]'hi_mod = lB[i.1]'(by omega) := by
            congr 1
          rw [← hget]; exact hb0
        exact hbad ⟨i, by rw [hi_eq]; exact ha0, hb0'⟩
    inj := fun a₁ a₂ ha₁ ha₂ heq => by
      let i1 := Classical.choose (hex_idxA a₁ ha₁)
      let i2 := Classical.choose (hex_idxA a₂ ha₂)
      have h1 : (i1.1 + shift) % r < lB.length := by have := Nat.mod_lt (i1.1 + shift) (by omega : 0 < r); omega
      have h2 : (i2.1 + shift) % r < lB.length := by have := Nat.mod_lt (i2.1 + shift) (by omega : 0 < r); omega
      have hm₁ : mateFn a₁ = lB[(i1.1 + shift) % r]'h1 := by simp [mateFn, ha₁, i1]
      have hm₂ : mateFn a₂ = lB[(i2.1 + shift) % r]'h2 := by simp [mateFn, ha₂, i2]
      rw [hm₁, hm₂] at heq
      have hidx := nodup_getElem_inj' hlB_nd h1 h2 heq
      have hi_eq := hmod_inj i1 i2 hidx
      have hs1 : lA[i1.1]'(by omega) = a₁ := Classical.choose_spec (hex_idxA a₁ ha₁)
      have hs2 : lA[i2.1]'(by omega) = a₂ := Classical.choose_spec (hex_idxA a₂ ha₂)
      have h12 : lA[i1.1]'(by omega) = lA[i2.1]'(by omega) := by
        congr 1; exact congrArg Fin.val hi_eq
      exact hs1.symm.trans (h12.trans hs2)
    surj := fun b hb => by
      rcases hex_idxB b hb with ⟨j, hj⟩
      let i_val := (j.1 + r - shift) % r
      have hi_lt : i_val < r := Nat.mod_lt _ (by omega)
      let i : Fin r := ⟨i_val, hi_lt⟩
      let a := lA[i.1]'(by omega)
      have ha : R (.inl a) := (hlA_mem a).mp (List.getElem_mem _)
      refine ⟨a, ha, ?_⟩
      let ic := Classical.choose (hex_idxA a ha)
      have hic_lt : (ic.1 + shift) % r < lB.length := by have := Nat.mod_lt (ic.1 + shift) (by omega : 0 < r); omega
      have hm : mateFn a = lB[(ic.1 + shift) % r]'hic_lt := by simp [mateFn, ha, ic]
      have hch : ic = i :=
        Fin.ext (nodup_getElem_inj' hlA_nd (by omega) (by omega) (Classical.choose_spec (hex_idxA a ha)))
      have hmod_back : (ic.1 + shift) % r = j.1 := by
        rw [hch]
        dsimp only [i, i_val]
        have hjlt := j.2
        by_cases hjs : shift ≤ j.1
        · rw [show j.1 + r - shift = r + (j.1 - shift) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega : j.1 - shift < r), show j.1 - shift + shift = j.1 by omega,
            Nat.mod_eq_of_lt hjlt]
        · rw [Nat.mod_eq_of_lt (by omega : j.1 + r - shift < r),
            show j.1 + r - shift + shift = j.1 + r by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hjlt]
      rw [hm]
      have hget : lB[(ic.1 + shift) % r]'hic_lt = lB[j.1]'(by omega) := by congr 1
      rw [hget, hj]
  }⟩

/-- For every `n ≥ 4`, `K_{n,n} - ab` is a brace. -/
theorem kn_minus_edge_is_brace (n : Nat) (hn : 4 ≤ n) : (knMinusEdge n).IsBrace := by
  let G := knMinusEdge n
  have hconn : G.IsConnected := by
    let a1 : Fin n := ⟨1, by omega⟩
    let b1 : Fin n := ⟨1, by omega⟩
    have hreach_a1 : ∀ v : V n, G.ReachIn (fun _ => True) (.inl a1) v := by
      intro v
      cases v with
      | inr b =>
        exact ReachIn.step (ReachIn.refl trivial) trivial (by show ¬ (1 = 0 ∧ b.1 = 0); omega)
      | inl a =>
        have h1 : G.ReachIn (fun _ => True) (.inl a1) (.inr b1) :=
          ReachIn.step (ReachIn.refl trivial) trivial (by show ¬ (1 = 0 ∧ 1 = 0); omega)
        exact ReachIn.step h1 trivial (by show ¬ (a.1 = 0 ∧ 1 = 0); omega)
    refine ⟨⟨.inl a1, trivial⟩, fun x y _ _ => G.reachIn_trans (G.reachIn_symm (hreach_a1 x)) (hreach_a1 y)⟩
  refine ⟨hconn, Or.inr ⟨by omega, ?_, ?_⟩⟩
  · exact knMinusEdge_pm_of_balanced n (VInPart (fun _ => True) (fun _ => True)) n (by omega)
      (by simpa [VInPart] using cardFin_true n) (by simpa [VInPart] using cardFin_true n)
  · intro M hMlen hM
    cases M with
    | nil => simp at hMlen
    | cons e1 rest =>
      cases rest with
      | nil => simp at hMlen
      | cons e2 rest2 =>
        cases rest2 with
        | cons _ _ => simp at hMlen
        | nil =>
          rcases e1 with ⟨a1, b1⟩
          rcases e2 with ⟨a2, b2⟩
          rcases hM with ⟨hndA, hndB, hadjM⟩
          have ha12 : a1 ≠ a2 := by
            simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hndA
            exact fun e => hndA.1 e
          have hb12 : b1 ≠ b2 := by
            simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hndB
            exact fun e => hndB.1 e
          have hadj1 : (knMinusEdge n).adjAB a1 b1 := (hadjM (a1, b1) (by simp)).2.2
          have hadj2 : (knMinusEdge n).adjAB a2 b2 := (hadjM (a2, b2) (by simp)).2.2
          let R : V n → Prop := fun v =>
            match v with
            | .inl a => a ≠ a1 ∧ a ≠ a2
            | .inr b => b ≠ b1 ∧ b ≠ b2
          have hRA : cardFin n (fun a => R (.inl a)) = n - 2 := by
            have hsp := cardFin_add_compl (fun _ : Fin n => True) (fun a => a = a1 ∨ a = a2)
            rw [cardFin_true n] at hsp
            have h2 : cardFin n (fun a => True ∧ (a = a1 ∨ a = a2)) = 2 := by
              have hu := cardFin_union_disjoint (P := fun a => a = a1) (Q := fun a => a = a2)
                (fun _ ⟨e1, e2⟩ => ha12 (e1.symm.trans e2))
              rw [cardFin_singleton, cardFin_singleton] at hu
              exact (cardFin_congr (fun _ => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩)).trans hu
            have hrem : cardFin n (fun a => True ∧ ¬ (a = a1 ∨ a = a2)) = cardFin n (fun a => R (.inl a)) :=
              cardFin_congr (fun a => ⟨fun ⟨_, h⟩ => ⟨fun e => h (Or.inl e), fun e => h (Or.inr e)⟩,
                fun ⟨h1, h2⟩ => ⟨trivial, fun h => h.elim h1 h2⟩⟩)
            omega
          have hRB : cardFin n (fun b => R (.inr b)) = n - 2 := by
            have hsp := cardFin_add_compl (fun _ : Fin n => True) (fun b => b = b1 ∨ b = b2)
            rw [cardFin_true n] at hsp
            have h2 : cardFin n (fun b => True ∧ (b = b1 ∨ b = b2)) = 2 := by
              have hu := cardFin_union_disjoint (P := fun b => b = b1) (Q := fun b => b = b2)
                (fun _ ⟨e1, e2⟩ => hb12 (e1.symm.trans e2))
              rw [cardFin_singleton, cardFin_singleton] at hu
              exact (cardFin_congr (fun _ => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩)).trans hu
            have hrem : cardFin n (fun b => True ∧ ¬ (b = b1 ∨ b = b2)) = cardFin n (fun b => R (.inr b)) :=
              cardFin_congr (fun b => ⟨fun ⟨_, h⟩ => ⟨fun e => h (Or.inl e), fun e => h (Or.inr e)⟩,
                fun ⟨h1, h2⟩ => ⟨trivial, fun h => h.elim h1 h2⟩⟩)
            omega
          rcases knMinusEdge_pm_of_balanced n R (n - 2) (by omega) hRA hRB with ⟨pmR⟩
          let mateFull : Fin n → Fin n := fun a =>
            if a = a1 then b1 else if a = a2 then b2 else pmR.mate a
          refine ⟨{
            mate := mateFull
            adj := fun a _ => by
              refine ⟨trivial, ?_⟩
              dsimp only [mateFull]
              by_cases h1 : a = a1
              · simp only [h1, ite_true]; exact hadj1
              · by_cases h2 : a = a2
                · simp only [h1, ite_false]; simp only [h2, ite_true]; exact hadj2
                · simp only [h1, h2, ite_false]; exact (pmR.adj a ⟨h1, h2⟩).2
            inj := fun x y _ _ heq => by
              dsimp only [mateFull] at heq
              by_cases hx1 : x = a1 <;> by_cases hy1 : y = a1
              · exact hx1.trans hy1.symm
              · simp only [hx1, hy1, ite_true, ite_false] at heq
                by_cases hy2 : y = a2
                · simp only [hy2, ite_true] at heq; exact False.elim (hb12 heq)
                · simp only [hy2, ite_false] at heq; exact False.elim ((pmR.adj y ⟨hy1, hy2⟩).1.1 heq.symm)
              · simp only [hx1, hy1, ite_false, ite_true] at heq
                by_cases hx2 : x = a2
                · simp only [hx2, ite_true] at heq; exact False.elim (hb12 heq.symm)
                · simp only [hx2, ite_false] at heq; exact False.elim ((pmR.adj x ⟨hx1, hx2⟩).1.1 heq)
              · simp only [hx1, hy1, ite_false] at heq
                by_cases hx2 : x = a2 <;> by_cases hy2 : y = a2
                · exact hx2.trans hy2.symm
                · simp only [hx2, hy2, ite_true, ite_false] at heq; exact False.elim ((pmR.adj y ⟨hy1, hy2⟩).1.2 heq.symm)
                · simp only [hx2, hy2, ite_false, ite_true] at heq; exact False.elim ((pmR.adj x ⟨hx1, hx2⟩).1.2 heq)
                · simp only [hx2, hy2, ite_false] at heq; exact pmR.inj x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ heq
            surj := fun b _ => by
              by_cases h1 : b = b1
              · exact ⟨a1, trivial, by simp [mateFull, h1]⟩
              · by_cases h2 : b = b2
                · exact ⟨a2, trivial, by simp [mateFull, ha12.symm, h2]⟩
                · rcases pmR.surj b ⟨h1, h2⟩ with ⟨a, ⟨ha1, ha2⟩, hma⟩
                  exact ⟨a, trivial, by simp [mateFull, ha1, ha2, hma]⟩
          }, fun e he => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl
            · simp [mateFull]
            · simp [mateFull, ha12.symm]⟩

/-- Every simple cycle of length `≤ 2n - 4` in `K_{n,n} - ab` (`n ≥ 4`) is conformal. -/
theorem kn_minus_edge_short_cycle_conformal (n : Nat) (hn : 4 ≤ n)
    (C : (knMinusEdge n).SimpleCycle) (hlen : C.verts.length ≤ 2 * n - 4) :
    (knMinusEdge n).HasPerfectMatchingOut (fun v => v ∉ C.verts) := by
  obtain ⟨left, right⟩ := C.residual_shore_sizes
  exact knMinusEdge_pm_of_balanced n _ _ (by omega) left right

private theorem nodup_map_of_inj {α β : Type _} (f : α → β)
    (hinj : ∀ x y, f x = f y → x = y) : ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: as, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_of_inj f hinj hnd.2⟩
    rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
    exact hnd.1 ((hinj b a hba) ▸ hb)

/-- For every `n ≥ 4`, `K_{n,n} - ab` contains a nonconformal simple cycle of length `2n - 2`
(spanning `K_{n,n} - {a, b}`, whose complement is the non-adjacent pair `{a, b}`). -/
theorem kn_minus_edge_exists_nonconformal_cycle (n : Nat) (hn : 4 ≤ n) :
    ∃ C : (knMinusEdge n).SimpleCycle,
      C.verts.length = 2 * n - 2 ∧
      ¬ (knMinusEdge n).HasPerfectMatchingOut (fun v => v ∉ C.verts) := by
  let G := knMinusEdge n
  let mkV : Fin (2 * (n - 1)) → V n := fun idx =>
    if idx.1 % 2 = 0 then .inl ⟨idx.1 / 2 + 1, by omega⟩
    else .inr ⟨idx.1 / 2 + 1, by omega⟩
  let l : List (V n) := (List.finRange (2 * (n - 1))).map mkV
  have hl_len : l.length = 2 * n - 2 := by
    dsimp only [l]; rw [List.length_map, List.length_finRange]; omega
  have hl_get : ∀ (i : Nat) (hi : i < l.length),
      l[i]'hi = if i % 2 = 0 then .inl ⟨i / 2 + 1, by omega⟩ else .inr ⟨i / 2 + 1, by omega⟩ := by
    intro i hi
    have hi' : i < 2 * (n - 1) := by rw [hl_len] at hi; omega
    dsimp only [l, mkV]
    simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
  have hl_nd : l.Nodup := by
    apply nodup_map_of_inj mkV _ (List.nodup_finRange _)
    intro i j heq
    dsimp only [mkV] at heq
    by_cases h1 : i.1 % 2 = 0 <;> by_cases h2 : j.1 % 2 = 0 <;> simp only [h1, h2, ite_true, ite_false] at heq
    · have hv := congrArg Fin.val (Sum.inl.inj heq); dsimp only at hv; exact Fin.ext (by omega)
    · exact False.elim (Sum.inl_ne_inr heq)
    · exact False.elim (Sum.inr_ne_inl heq)
    · have hv := congrArg Fin.val (Sum.inr.inj heq); dsimp only at hv; exact Fin.ext (by omega)
  have hl_chain : G.AdjChain l := by
    apply G.adjChain_of_getElem l
    intro i hi
    rw [hl_get i (by omega), hl_get (i + 1) hi]
    by_cases h1 : i % 2 = 0
    · have h2 : (i + 1) % 2 ≠ 0 := by omega
      simp only [h1, h2, ite_true, ite_false]
      show ¬ (i / 2 + 1 = 0 ∧ (i + 1) / 2 + 1 = 0); omega
    · have h2 : (i + 1) % 2 = 0 := by omega
      simp only [h1, h2, ite_true, ite_false]
      show ¬ ((i + 1) / 2 + 1 = 0 ∧ i / 2 + 1 = 0); omega
  have hl_wrap : G.adj (l[l.length - 1]'(by omega)) (l[0]'(by omega)) := by
    rw [hl_get (l.length - 1) (by omega), hl_get 0 (by omega)]
    have hodd : (l.length - 1) % 2 ≠ 0 := by omega
    simp only [hodd, ite_false, show (0 : Nat) % 2 = 0 from rfl, ite_true]
    show ¬ (0 / 2 + 1 = 0 ∧ (l.length - 1) / 2 + 1 = 0); omega
  let C := G.simpleCycleOfChain l (by omega) hl_nd hl_chain hl_wrap
  refine ⟨C, hl_len, fun ⟨pm⟩ => ?_⟩
  let a0 : Fin n := ⟨0, by omega⟩
  have ha0_not : (.inl a0 : V n) ∉ C.verts := by
    intro hm
    rcases List.mem_iff_getElem.mp hm with ⟨i, hi, heq⟩
    change l[i]'hi = .inl a0 at heq
    rw [hl_get i hi] at heq
    by_cases h1 : i % 2 = 0 <;> simp only [h1, ite_true, ite_false] at heq
    · have hv := congrArg Fin.val (Sum.inl.inj heq); dsimp only [a0] at hv; omega
    · exact Sum.inr_ne_inl heq
  have ⟨hmb_not, hadj0⟩ := pm.adj a0 ha0_not
  have hmb_zero : (pm.mate a0).1 = 0 := by
    exact Classical.byContradiction fun hnz => by
      apply hmb_not
      have hidx_lt : 2 * ((pm.mate a0).1 - 1) + 1 < l.length := by
        have := (pm.mate a0).2; omega
      have hget := hl_get (2 * ((pm.mate a0).1 - 1) + 1) hidx_lt
      have hodd : (2 * ((pm.mate a0).1 - 1) + 1) % 2 ≠ 0 := by omega
      simp only [hodd, ite_false] at hget
      have hval : (2 * ((pm.mate a0).1 - 1) + 1) / 2 + 1 = (pm.mate a0).1 := by omega
      have heqB : l[2 * ((pm.mate a0).1 - 1) + 1]'hidx_lt = .inr (pm.mate a0) := by
        rw [hget]; exact congrArg Sum.inr (Fin.ext hval)
      exact heqB ▸ List.getElem_mem hidx_lt
  exact hadj0 ⟨rfl, hmb_zero⟩

end KnMinusEdge
end BipGraph
end GorskyKuske
