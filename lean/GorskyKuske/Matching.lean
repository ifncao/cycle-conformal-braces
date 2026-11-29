/-
Copyright (c) 2026 Open Math Problems Contributors.
Perfect matchings, isolated imbalance obstruction, Hall's condition,
m-extendability, Plummer's downward extendability (for n ≥ 2m - 1),
braces, simple cycles, cycle-conformality, and Lemma 6.2 (Neighborhood Non-Cyclability).
-/
import GorskyKuske.Graph

namespace GorskyKuske

open Classical

namespace BipGraph

section Matching
variable {n : Nat} (G : BipGraph n)

/-- Predicate restricting vertices to `UA ⊆ A` and `UB ⊆ B`. -/
def VInPart (UA UB : Fin n → Prop) : V n → Prop
  | .inl a => UA a
  | .inr b => UB b

/-- A perfect matching of the induced subgraph `G[R]`. -/
structure PerfectMatchingOut (R : V n → Prop) where
  mate : Fin n → Fin n
  adj : ∀ a, R (.inl a) → R (.inr (mate a)) ∧ G.adjAB a (mate a)
  inj : ∀ a₁ a₂, R (.inl a₁) → R (.inl a₂) → mate a₁ = mate a₂ → a₁ = a₂
  surj : ∀ b, R (.inr b) → ∃ a, R (.inl a) ∧ mate a = b

def HasPerfectMatchingOut (R : V n → Prop) : Prop := Nonempty (G.PerfectMatchingOut R)
def HasPerfectMatching : Prop := G.HasPerfectMatchingOut (fun _ => True)

theorem balanced_of_perfectMatchingOut {R : V n → Prop} (pm : G.PerfectMatchingOut R) :
    cardFin n (fun a => R (.inl a)) = cardFin n (fun b => R (.inr b)) :=
  cardFin_eq_of_bij pm.mate (fun a => R (.inl a)) (fun b => R (.inr b))
    (fun a ha => (pm.adj a ha).1)
    (fun a₁ ha₁ a₂ ha₂ => pm.inj a₁ a₂ ha₁ ha₂)
    pm.surj

/-- Isolated remnant with `A`-excess kills any perfect matching in `R`. -/
theorem no_pm_of_isolated_imbalance_A {R D : V n → Prop} (pm : G.PerfectMatchingOut R)
    (hDR : ∀ x, D x → R x)
    (hclosed : ∀ a b, D (.inl a) → R (.inr b) → G.adjAB a b → D (.inr b)) :
    cardFin n (fun a => D (.inl a)) ≤ cardFin n (fun b => D (.inr b)) := by
  apply cardFin_le_of_inj pm.mate (fun a => D (.inl a)) (fun b => D (.inr b))
  · intro a ha
    have hRa := hDR (.inl a) ha
    have ⟨hRb, hadj⟩ := pm.adj a hRa
    exact hclosed a (pm.mate a) ha hRb hadj
  · intro a₁ ha₁ a₂ ha₂ heq
    exact pm.inj a₁ a₂ (hDR _ ha₁) (hDR _ ha₂) heq

/-- Symmetric version: isolated remnant with `B`-excess kills any perfect matching in `R`. -/
theorem no_pm_of_isolated_imbalance_B {R D : V n → Prop} (pm : G.PerfectMatchingOut R)
    (hDR : ∀ x, D x → R x)
    (hclosed : ∀ b a, D (.inr b) → R (.inl a) → G.adjAB a b → D (.inl a)) :
    cardFin n (fun b => D (.inr b)) ≤ cardFin n (fun a => D (.inl a)) := by
  have hle_b : ∀ b, D (.inr b) → ∃ a, D (.inl a) ∧ pm.mate a = b := by
    intro b hb
    rcases pm.surj b (hDR (.inr b) hb) with ⟨a, hRa, hmate⟩
    have hadj : G.adjAB a b := by
      have := (pm.adj a hRa).2
      rwa [hmate] at this
    exact ⟨a, hclosed b a hb hRa hadj, hmate⟩
  by_cases hne : ∃ b, D (.inr b)
  · rcases hne with ⟨b₀, hb₀⟩
    rcases hle_b b₀ hb₀ with ⟨a₀, _⟩
    let inv : Fin n → Fin n := fun b =>
      if h : D (.inr b) then Classical.choose (hle_b b h) else a₀
    apply cardFin_le_of_inj inv (fun b => D (.inr b)) (fun a => D (.inl a))
    · intro b hb
      have hinv : inv b = Classical.choose (hle_b b hb) := by simp [inv, hb]
      rw [hinv]
      exact (Classical.choose_spec (hle_b b hb)).1
    · intro b₁ hb₁ b₂ hb₂ heq
      have h1 := Classical.choose_spec (hle_b b₁ hb₁)
      have h2 := Classical.choose_spec (hle_b b₂ hb₂)
      have hv1 : inv b₁ = Classical.choose (hle_b b₁ hb₁) := by simp [inv, hb₁]
      have hv2 : inv b₂ = Classical.choose (hle_b b₂ hb₂) := by simp [inv, hb₂]
      rw [← h1.2, ← h2.2, ← hv1, ← hv2, heq]
  · have hz : cardFin n (fun b => D (.inr b)) = 0 :=
      cardFin_eq_zero_iff.mpr (fun b hb => hne ⟨b, hb⟩)
    omega

/-- Hall's condition inside any subgraph `G[R]` admitting a perfect matching. -/
theorem hall_of_perfectMatchingOut {R : V n → Prop} (pm : G.PerfectMatchingOut R)
    (S : Fin n → Prop) (hSR : ∀ a, S a → R (.inl a)) :
    cardFin n S ≤ cardFin n (fun b => R (.inr b) ∧ ∃ a, S a ∧ G.adjAB a b) := by
  apply cardFin_le_of_inj pm.mate S (fun b => R (.inr b) ∧ ∃ a, S a ∧ G.adjAB a b)
  · intro a ha
    have ⟨hRb, hadj⟩ := pm.adj a (hSR a ha)
    exact ⟨hRb, a, ha, hadj⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    exact pm.inj a₁ a₂ (hSR a₁ ha₁) (hSR a₂ ha₂) heq

/-- Matching `M` inside `UA × UB` represented as a list of edges. -/
def IsMatchingIn (UA UB : Fin n → Prop) (M : List (Fin n × Fin n)) : Prop :=
  (M.map Prod.fst).Nodup ∧ (M.map Prod.snd).Nodup ∧
    ∀ e ∈ M, UA e.1 ∧ UB e.2 ∧ G.adjAB e.1 e.2

/-- Subgraph `m`-extendability on `(UA, UB)`: has a PM, and every `m`-matching extends to a PM. -/
def IsMExtendableIn (UA UB : Fin n → Prop) (m : Nat) : Prop :=
  G.HasPerfectMatchingOut (VInPart UA UB) ∧
  ∀ M : List (Fin n × Fin n), M.length = m → G.IsMatchingIn UA UB M →
    ∃ pm : G.PerfectMatchingOut (VInPart UA UB), ∀ e ∈ M, pm.mate e.1 = e.2

def IsMExtendable (m : Nat) : Prop :=
  G.IsMExtendableIn (fun _ => True) (fun _ => True) m

/-- A brace (Lovász–Plummer): connected bipartite graph of order `≥ 4` (`n ≥ 2`) which is either
`K_{2,2}` or `2`-extendable (`n ≥ 3`). -/
def IsBrace : Prop :=
  G.IsConnected ∧ ((n = 2 ∧ G.IsCompleteBipartite) ∨ (3 ≤ n ∧ G.IsMExtendable 2))

theorem isBrace_n_ge_two (hb : G.IsBrace) : 2 ≤ n := by
  rcases hb.2 with ⟨rfl, _⟩ | ⟨h3, _⟩ <;> omega

theorem isBrace_two_extendable_of_n_ge_three (hb : G.IsBrace) (hn : 3 ≤ n) :
    G.IsMExtendable 2 := by
  rcases hb.2 with ⟨rfl, _⟩ | ⟨_, hext⟩
  · omega
  · exact hext

/-- Helper: distinct edges in a matching map injectively to covered vertices. -/
theorem card_matching_left_le {UA UB : Fin n → Prop} {M : List (Fin n × Fin n)}
    (_hM : G.IsMatchingIn UA UB M) :
    cardFin n (fun a => UA a ∧ ∃ e ∈ M, e.1 = a) ≤ M.length := by
  let lA := M.map Prod.fst
  have h1 : cardFin n (fun a => UA a ∧ ∃ e ∈ M, e.1 = a) ≤
      listCard lA (fun _ => True) := by
    apply listCard_le_of_inj (List.nodup_finRange n) id
      (fun a => UA a ∧ ∃ e ∈ M, e.1 = a) (fun _ => True)
    · rintro a _ ⟨_, e, he, hae⟩
      refine ⟨?_, trivial⟩
      rw [← hae]
      exact List.mem_map_of_mem he
    · intro _ _ _ _ _ _ heq; exact heq
  rw [listCard_true] at h1
  simpa [lA, List.length_map] using h1

theorem card_matching_right_le {UA UB : Fin n → Prop} {M : List (Fin n × Fin n)}
    (_hM : G.IsMatchingIn UA UB M) :
    cardFin n (fun b => UB b ∧ ∃ e ∈ M, e.2 = b) ≤ M.length := by
  let lB := M.map Prod.snd
  have h1 : cardFin n (fun b => UB b ∧ ∃ e ∈ M, e.2 = b) ≤
      listCard lB (fun _ => True) := by
    apply listCard_le_of_inj (List.nodup_finRange n) id
      (fun b => UB b ∧ ∃ e ∈ M, e.2 = b) (fun _ => True)
    · rintro b _ ⟨_, e, he, hbe⟩
      refine ⟨?_, trivial⟩
      rw [← hbe]
      exact List.mem_map_of_mem he
    · intro _ _ _ _ _ _ heq; exact heq
  rw [listCard_true] at h1
  simpa [lB, List.length_map] using h1

/-- Elementary pigeonhole downward extendability under `2 * m - 1 ≤ |UA|`:
every `m`-extendable balanced induced subgraph is `(m - 1)`-extendable.
(Covers ALL braces `m = 2, n ≥ 3` and ALL steps in `Theorem 6.1` where `δ(G) ≥ 2m`.) -/
theorem isMExtendableIn_pred_of_ge {UA UB : Fin n → Prop} {m : Nat}
    (hm : 1 ≤ m) (hbal : cardFin n UA = cardFin n UB)
    (hsize : 2 * m - 1 ≤ cardFin n UA)
    (hext : G.IsMExtendableIn UA UB m) :
    G.IsMExtendableIn UA UB (m - 1) := by
  refine ⟨hext.1, ?_⟩
  intro M hlen hM
  rcases hext.1 with ⟨pm0⟩
  let MA : Fin n → Prop := fun a => UA a ∧ ∃ e ∈ M, e.1 = a
  let MB : Fin n → Prop := fun b => UB b ∧ ∃ e ∈ M, e.2 = b
  let UA_rem : Fin n → Prop := fun a => UA a ∧ ¬ MA a
  have hMA : cardFin n MA ≤ m - 1 := by
    simpa [MA, hlen] using G.card_matching_left_le hM
  have hMB : cardFin n MB ≤ m - 1 := by
    simpa [MB, hlen] using G.card_matching_right_le hM
  have hsplit : cardFin n (fun a => UA a ∧ MA a) + cardFin n UA_rem = cardFin n UA :=
    cardFin_add_compl UA MA
  have hMA_eq : cardFin n (fun a => UA a ∧ MA a) = cardFin n MA :=
    cardFin_congr (fun a => ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩)
  have hUA_rem : m ≤ cardFin n UA_rem := by omega
  have hex_disj : ∃ a₀ : Fin n, UA_rem a₀ ∧ ¬ MB (pm0.mate a₀) := by
    exact Classical.byContradiction fun hnone => by
      have hall : ∀ a, UA_rem a → MB (pm0.mate a) := fun a ha =>
        Classical.byContradiction fun hmb => hnone ⟨a, ha, hmb⟩
      have hle : cardFin n UA_rem ≤ cardFin n MB := by
        apply cardFin_le_of_inj pm0.mate UA_rem MB hall
        intro a₁ ha₁ a₂ ha₂ heq
        exact pm0.inj a₁ a₂ ha₁.1 ha₂.1 heq
      omega
  rcases hex_disj with ⟨a₀, ⟨ha₀UA, ha₀nM⟩, hmb0⟩
  let b₀ := pm0.mate a₀
  have hpm0 := pm0.adj a₀ ha₀UA
  have hb₀UB : UB b₀ := hpm0.1
  have hab0 : G.adjAB a₀ b₀ := hpm0.2
  have ha₀_notin : a₀ ∉ M.map Prod.fst := by
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨e, he, hae⟩
    exact ha₀nM ⟨ha₀UA, e, he, hae⟩
  have hb₀_notin : b₀ ∉ M.map Prod.snd := by
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨e, he, hbe⟩
    exact hmb0 ⟨hb₀UB, e, he, hbe⟩
  let M' := (a₀, b₀) :: M
  have hM'_len : M'.length = m := by simp [M', hlen]; omega
  have hM' : G.IsMatchingIn UA UB M' := by
    refine ⟨?_, ?_, ?_⟩
    · rw [List.map_cons, List.nodup_cons]
      exact ⟨ha₀_notin, hM.1⟩
    · rw [List.map_cons, List.nodup_cons]
      exact ⟨hb₀_notin, hM.2.1⟩
    · intro e he
      rw [List.mem_cons] at he
      rcases he with rfl | heM
      · exact ⟨ha₀UA, hb₀UB, hab0⟩
      · exact hM.2.2 e heM
  rcases hext.2 M' hM'_len hM' with ⟨pm, hpm⟩
  exact ⟨pm, fun e he => hpm e (List.mem_cons_of_mem _ he)⟩

/-- Downward closure to `1`-extendability under `2 * m - 1 ≤ |UA|`. -/
theorem isMExtendableIn_one_of_ge {UA UB : Fin n → Prop} {m : Nat}
    (hm : 1 ≤ m) (hbal : cardFin n UA = cardFin n UB)
    (hsize : 2 * m - 1 ≤ cardFin n UA)
    (hext : G.IsMExtendableIn UA UB m) :
    G.IsMExtendableIn UA UB 1 := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; exact hext
    · have hk1 : 1 ≤ k := by omega
      have hpred := G.isMExtendableIn_pred_of_ge (by omega) hbal hsize hext
      exact ih hk1 (by omega) hpred

/-- Deleting a matched edge `(a₁, b₁)` leaves an `(m - 1)`-extendable subgraph. -/
theorem isMExtendableIn_del_edge {UA UB : Fin n → Prop} {m : Nat} (hm : 1 ≤ m)
    (hbal : cardFin n UA = cardFin n UB) (hsize : 2 * m - 1 ≤ cardFin n UA)
    {a₁ b₁ : Fin n} (ha₁ : UA a₁) (hb₁ : UB b₁) (hadj : G.adjAB a₁ b₁)
    (hext : G.IsMExtendableIn UA UB m) :
    G.IsMExtendableIn (fun a => UA a ∧ a ≠ a₁) (fun b => UB b ∧ b ≠ b₁) (m - 1) := by
  let UA' : Fin n → Prop := fun a => UA a ∧ a ≠ a₁
  let UB' : Fin n → Prop := fun b => UB b ∧ b ≠ b₁
  have extend_pm : ∀ (M : List (Fin n × Fin n)), M.length = m - 1 → G.IsMatchingIn UA' UB' M →
      ∃ pm : G.PerfectMatchingOut (VInPart UA' UB'), ∀ e ∈ M, pm.mate e.1 = e.2 := by
    intro M hlen hM
    let M' := (a₁, b₁) :: M
    have ha₁_notin : a₁ ∉ M.map Prod.fst := by
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨e, he, hae⟩
      have := (hM.2.2 e he).1
      exact this.2 hae
    have hb₁_notin : b₁ ∉ M.map Prod.snd := by
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨e, he, hbe⟩
      have := (hM.2.2 e he).2.1
      exact this.2 hbe
    have hM'_len : M'.length = m := by simp [M', hlen]; omega
    have hM' : G.IsMatchingIn UA UB M' := by
      refine ⟨?_, ?_, ?_⟩
      · rw [List.map_cons, List.nodup_cons]; exact ⟨ha₁_notin, hM.1⟩
      · rw [List.map_cons, List.nodup_cons]; exact ⟨hb₁_notin, hM.2.1⟩
      · intro e he
        rw [List.mem_cons] at he
        rcases he with rfl | heM
        · exact ⟨ha₁, hb₁, hadj⟩
        · have := hM.2.2 e heM
          exact ⟨this.1.1, this.2.1.1, this.2.2⟩
    rcases hext.2 M' hM'_len hM' with ⟨pm, hpm⟩
    have hpm_ab : pm.mate a₁ = b₁ := hpm (a₁, b₁) List.mem_cons_self
    refine ⟨{
      mate := pm.mate
      adj := fun a ⟨ha, hne⟩ => by
        have hp := pm.adj a ha
        have hnb : pm.mate a ≠ b₁ := by
          intro heq
          exact hne (pm.inj a a₁ ha ha₁ (heq.trans hpm_ab.symm))
        exact ⟨⟨hp.1, hnb⟩, hp.2⟩
      inj := fun x₁ x₂ h1 h2 => pm.inj x₁ x₂ h1.1 h2.1
      surj := fun b ⟨hb, hnb⟩ => by
        rcases pm.surj b hb with ⟨a, ha, hmate⟩
        have hna : a ≠ a₁ := fun heq => hnb (by rw [← hmate, heq, hpm_ab])
        exact ⟨a, ⟨ha, hna⟩, hmate⟩
    }, fun e he => hpm e (List.mem_cons_of_mem _ he)⟩
  constructor
  · have h1ext := G.isMExtendableIn_one_of_ge hm hbal hsize hext
    have hM1 : G.IsMatchingIn UA UB [(a₁, b₁)] := by
      refine ⟨List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
        List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
      intro e he
      simp at he
      subst he
      exact ⟨ha₁, hb₁, hadj⟩
    rcases h1ext.2 [(a₁, b₁)] rfl hM1 with ⟨pm, hpm⟩
    have hpm_ab : pm.mate a₁ = b₁ := hpm (a₁, b₁) List.mem_cons_self
    exact ⟨{
      mate := pm.mate
      adj := fun a ⟨ha, hne⟩ => by
        have hp := pm.adj a ha
        have hnb : pm.mate a ≠ b₁ := fun heq => hne (pm.inj a a₁ ha ha₁ (heq.trans hpm_ab.symm))
        exact ⟨⟨hp.1, hnb⟩, hp.2⟩
      inj := fun x₁ x₂ h1 h2 => pm.inj x₁ x₂ h1.1 h2.1
      surj := fun b ⟨hb, hnb⟩ => by
        rcases pm.surj b hb with ⟨a, ha, hmate⟩
        exact ⟨a, ⟨ha, fun heq => hnb (by rw [← hmate, heq, hpm_ab])⟩, hmate⟩
    }⟩
  · exact extend_pm

/-- Simple cycle in `G`: duplicate-free list of length ≥ 3 with cyclic edges. -/
structure SimpleCycle where
  verts : List (V n)
  len_ge : 3 ≤ verts.length
  nodup : verts.Nodup
  edges : ∀ i : Fin verts.length,
    G.adj (verts[i.1]'i.2) (verts[(i.1 + 1) % verts.length]'(Nat.mod_lt _ (by omega)))

def IsCycleConformal : Prop :=
  ∀ C : G.SimpleCycle, G.HasPerfectMatchingOut (fun x => ¬ x ∈ C.verts)

/-- **Lemma 6.2 (Neighborhood Non-Cyclability)**: In any cycle-conformal bipartite graph,
no simple cycle of `G - v` contains all neighbors of `v`. -/
theorem lemma_6_2_neighborhood_non_cyclable (hconf : G.IsCycleConformal) (v : V n)
    (C : G.SimpleCycle) (hCv : ∀ x ∈ C.verts, x ≠ v) :
    ¬ ∀ w, G.adj v w → w ∈ C.verts := by
  intro hall
  rcases hconf C with ⟨pm⟩
  have hv_out : v ∉ C.verts := fun hv => hCv v hv rfl
  cases v with
  | inl a =>
    let D : V n → Prop := fun x => x = .inl a
    have hDR : ∀ x, D x → x ∉ C.verts := by
      intro x hx
      subst hx
      exact hv_out
    have hclosed : ∀ x b, D (.inl x) → (.inr b) ∉ C.verts → G.adjAB x b → D (.inr b) := by
      intro x b hx hb hadj
      exfalso
      have hx' : x = a := by cases hx; rfl
      subst hx'
      exact hb (hall (.inr b) hadj)
    have hle := G.no_pm_of_isolated_imbalance_A pm hDR hclosed
    have h1 : cardFin n (fun x => D (.inl x)) = 1 := by
      simpa [D] using cardFin_singleton a
    have h0 : cardFin n (fun b => D (.inr b)) = 0 :=
      cardFin_eq_zero_iff.mpr (fun b h => Sum.inl_ne_inr h.symm)
    omega
  | inr b =>
    let D : V n → Prop := fun x => x = .inr b
    have hDR : ∀ x, D x → x ∉ C.verts := by
      intro x hx
      subst hx
      exact hv_out
    have hclosed : ∀ y x, D (.inr y) → (.inl x) ∉ C.verts → G.adjAB x y → D (.inl x) := by
      intro y x hy ha hadj
      exfalso
      have hy' : y = b := by cases hy; rfl
      subst hy'
      exact ha (hall (.inl x) hadj)
    have hle := G.no_pm_of_isolated_imbalance_B pm hDR hclosed
    have h1 : cardFin n (fun y => D (.inr y)) = 1 := by
      simpa [D] using cardFin_singleton b
    have h0 : cardFin n (fun x => D (.inl x)) = 0 :=
      cardFin_eq_zero_iff.mpr (fun x h => Sum.inl_ne_inr h)
    omega

end Matching
end BipGraph
end GorskyKuske
