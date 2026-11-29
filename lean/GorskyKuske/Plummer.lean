/-
Copyright (c) 2026 Open Math Problems Contributors.
Bipartite flip symmetry, Lemma 6.0 (Plummer's +m expansion criterion),
Theorem 6.1 (Brace / m-extendable δ ≥ 2m connectivity lifting to 2m-connectivity),
and Corollary 6.1 (every brace with δ ≥ 4 is ≥ 4-connected).
-/
import GorskyKuske.Matching

namespace GorskyKuske

open Classical

namespace BipGraph

section Flip
variable {n : Nat} (G : BipGraph n)

/-- Swap parts `A ↔ B` of a bipartite graph. -/
def flip : BipGraph n where
  adjAB b a := G.adjAB a b

def flipV : V n → V n
  | .inl a => .inr a
  | .inr b => .inl b

@[simp] theorem flipV_invol (x : V n) : flipV (flipV x) = x := by
  cases x <;> rfl

theorem flipV_inj {x y : V n} (h : flipV x = flipV y) : x = y := by
  have := congrArg flipV h
  simpa using this

theorem adj_flip_iff (x y : V n) : G.flip.adj x y ↔ G.adj (flipV x) (flipV y) := by
  cases x <;> cases y <;> simp [flip, flipV, adj]

theorem deg_flip (x : V n) : G.flip.deg x = G.deg (flipV x) := by
  simp only [deg]
  apply Nat.le_antisymm
  · apply cardV_le_of_inj flipV (fun w => G.flip.adj x w) (fun w => G.adj (flipV x) w)
    · intro w hw; exact (G.adj_flip_iff x w).mp hw
    · intro _ _ _ _ h; exact flipV_inj h
  · apply cardV_le_of_inj flipV (fun w => G.adj (flipV x) w) (fun w => G.flip.adj x w)
    · intro w hw
      rw [G.adj_flip_iff, flipV_invol]
      exact hw
    · intro _ _ _ _ h; exact flipV_inj h

theorem minDegAtLeast_flip {d : Nat} (h : G.MinDegAtLeast d) : G.flip.MinDegAtLeast d := by
  intro v; rw [G.deg_flip]; exact h (flipV v)

theorem reachIn_flip_iff {U : V n → Prop} (x y : V n) :
    G.flip.ReachIn U x y ↔ G.ReachIn (fun z => U (flipV z)) (flipV x) (flipV y) := by
  constructor
  · intro h
    induction h with
    | refl hx =>
      apply ReachIn.refl
      simpa using hx
    | step _ hz hadj ih =>
      exact ReachIn.step ih (by simpa using hz) ((G.adj_flip_iff _ _).mp hadj)
  · intro h
    have hinv : ∀ {a b : V n}, G.ReachIn (fun z => U (flipV z)) a b →
        G.flip.ReachIn U (flipV a) (flipV b) := by
      intro a b h'
      induction h' with
      | refl hx => exact ReachIn.refl hx
      | step _ hz hadj ih =>
        refine ReachIn.step ih hz ?_
        rw [G.adj_flip_iff, flipV_invol, flipV_invol]
        exact hadj
    simpa using hinv h

theorem vInPart_flip (UA UB : Fin n → Prop) (z : V n) :
    VInPart UA UB (flipV z) ↔ VInPart UB UA z := by
  cases z <;> rfl

theorem connectedIn_flip {U : V n → Prop} (h : G.ConnectedIn U) :
    G.flip.ConnectedIn (fun z => U (flipV z)) := by
  refine ⟨?_, ?_⟩
  · rcases h.1 with ⟨x, hx⟩
    exact ⟨flipV x, by simpa using hx⟩
  · intro x y hx hy
    rw [G.reachIn_flip_iff]
    exact G.reachIn_mono (fun z hz => by simpa using hz) (h.2 (flipV x) (flipV y) hx hy)

theorem connectedIn_vInPart_flip {UA UB : Fin n → Prop} (h : G.ConnectedIn (VInPart UA UB)) :
    G.flip.ConnectedIn (VInPart UB UA) := by
  have h0 := G.connectedIn_flip h
  refine ⟨?_, ?_⟩
  · rcases h0.1 with ⟨x, hx⟩
    exact ⟨x, (vInPart_flip UA UB x).mp hx⟩
  · intro x y hx hy
    have hr := h0.2 x y ((vInPart_flip UA UB x).mpr hx) ((vInPart_flip UA UB y).mpr hy)
    exact G.flip.reachIn_mono (fun z hz => (vInPart_flip UA UB z).mp hz) hr

theorem isVertexCutIn_flip {U S : V n → Prop} (h : G.IsVertexCutIn U S) :
    G.flip.IsVertexCutIn (fun z => U (flipV z)) (fun z => S (flipV z)) := by
  rcases h with ⟨x, y, hxU, hxnS, hyU, hynS, hnreach⟩
  refine ⟨flipV x, flipV y, by simpa using hxU, by simpa using hxnS,
    by simpa using hyU, by simpa using hynS, ?_⟩
  intro hreach
  apply hnreach
  rw [G.reachIn_flip_iff] at hreach
  simpa using hreach

theorem cardV_flip (P : V n → Prop) : cardV n (fun z => P (flipV z)) = cardV n P := by
  apply Nat.le_antisymm
  · exact cardV_le_of_inj flipV (fun z => P (flipV z)) P (fun _ h => h) (fun _ _ _ _ h => flipV_inj h)
  · apply cardV_le_of_inj flipV P (fun z => P (flipV z))
    · intro x hx; simpa using hx
    · intro _ _ _ _ h; exact flipV_inj h

/-- Inverted perfect matching on `G.flip`. -/
noncomputable def perfectMatchingOutFlip {UA UB : Fin n → Prop}
    (pm : G.PerfectMatchingOut (VInPart UA UB)) :
    G.flip.PerfectMatchingOut (VInPart UB UA) where
  mate b := if h : UB b then Classical.choose (pm.surj b h) else b
  adj b hb := by
    have hb' : UB b := hb
    have hsurj : VInPart UA UB (.inr b) := hb'
    have hm : (if h : UB b then Classical.choose (pm.surj b h) else b) =
        Classical.choose (pm.surj b hsurj) := by
      split
      · rfl
      · exact False.elim (‹¬ UB b› hb')
    have hsp := Classical.choose_spec (pm.surj b hsurj)
    have hadj := (pm.adj _ hsp.1).2
    rw [hm]
    rw [hsp.2] at hadj
    exact ⟨hsp.1, hadj⟩
  inj b₁ b₂ hb₁ hb₂ heq := by
    have hb₁' : UB b₁ := hb₁
    have hb₂' : UB b₂ := hb₂
    have hs₁ : VInPart UA UB (.inr b₁) := hb₁'
    have hs₂ : VInPart UA UB (.inr b₂) := hb₂'
    have hm₁ : (if h : UB b₁ then Classical.choose (pm.surj b₁ h) else b₁) =
        Classical.choose (pm.surj b₁ hs₁) := by
      split
      · rfl
      · exact False.elim (‹¬ UB b₁› hb₁')
    have hm₂ : (if h : UB b₂ then Classical.choose (pm.surj b₂ h) else b₂) =
        Classical.choose (pm.surj b₂ hs₂) := by
      split
      · rfl
      · exact False.elim (‹¬ UB b₂› hb₂')
    have h1 := Classical.choose_spec (pm.surj b₁ hs₁)
    have h2 := Classical.choose_spec (pm.surj b₂ hs₂)
    have heq' : Classical.choose (pm.surj b₁ hs₁) = Classical.choose (pm.surj b₂ hs₂) := by
      rw [← hm₁, ← hm₂]; exact heq
    rw [← h1.2, ← h2.2, heq']
  surj a ha := by
    have ha' : VInPart UA UB (.inl a) := ha
    have hp := pm.adj a ha'
    let b := pm.mate a
    have hb' : UB b := hp.1
    have hb : VInPart UB UA (.inl b) := hb'
    have hbs : VInPart UA UB (.inr b) := hb'
    refine ⟨b, hb, ?_⟩
    have hm : (if h : UB b then Classical.choose (pm.surj b h) else b) =
        Classical.choose (pm.surj b hbs) := by
      split
      · rfl
      · exact False.elim (‹¬ UB b› hb')
    have hsp := Classical.choose_spec (pm.surj b hbs)
    rw [hm]
    exact pm.inj _ a hsp.1 ha' hsp.2

theorem isMExtendableIn_flip {UA UB : Fin n → Prop} {m : Nat}
    (hext : G.IsMExtendableIn UA UB m) : G.flip.IsMExtendableIn UB UA m := by
  constructor
  · rcases hext.1 with ⟨pm⟩
    exact ⟨G.perfectMatchingOutFlip pm⟩
  · intro M hlen hM
    let M' := M.map (fun e => (e.2, e.1))
    have hM' : G.IsMatchingIn UA UB M' := by
      refine ⟨?_, ?_, ?_⟩
      · have : M'.map Prod.fst = M.map Prod.snd := by
          clear hM hlen; induction M with | nil => rfl | cons e es ih => simp [M', ih]
        rw [this]; exact hM.2.1
      · have : M'.map Prod.snd = M.map Prod.fst := by
          clear hM hlen; induction M with | nil => rfl | cons e es ih => simp [M', ih]
        rw [this]; exact hM.1
      · intro e he
        rw [List.mem_map] at he
        rcases he with ⟨e₀, he₀, rfl⟩
        have h0 := hM.2.2 e₀ he₀
        exact ⟨h0.2.1, h0.1, h0.2.2⟩
    rcases hext.2 M' (by simp [M', hlen]) hM' with ⟨pm, hpm⟩
    refine ⟨G.perfectMatchingOutFlip pm, ?_⟩
    intro e he
    have he' : (e.2, e.1) ∈ M' := List.mem_map_of_mem he
    have hmate := hpm (e.2, e.1) he'
    have h0 := hM.2.2 e he
    have he1 : UB e.1 := h0.1
    have hs1 : VInPart UA UB (.inr e.1) := he1
    have hinv : (G.perfectMatchingOutFlip pm).mate e.1 =
        Classical.choose (pm.surj e.1 hs1) := by
      dsimp [perfectMatchingOutFlip]
      split
      · rfl
      · exact False.elim (‹¬ UB e.1› he1)
    have hsp := Classical.choose_spec (pm.surj e.1 hs1)
    rw [hinv]
    exact pm.inj _ e.2 hsp.1 h0.2.1 (hsp.2.trans hmate.symm)

end Flip

section PlummerLemma
variable {n : Nat}

/-- Base step `m = 1` of Plummer's expansion criterion (generalized over `(UA, UB)`). -/
theorem plummer_base_one (G : BipGraph n) {UA UB : Fin n → Prop}
    (hconn : G.ConnectedIn (VInPart UA UB))
    (h1ext : G.IsMExtendableIn UA UB 1)
    (S : Fin n → Prop) (hSA : ∀ a, S a → UA a)
    (hSpos : 1 ≤ cardFin n S) (hSle : cardFin n S + 1 ≤ cardFin n UA) :
    cardFin n S + 1 ≤ cardFin n (fun b => UB b ∧ ∃ a, S a ∧ G.adjAB a b) := by
  let NB : Fin n → Prop := fun b => UB b ∧ ∃ a, S a ∧ G.adjAB a b
  rcases h1ext.1 with ⟨pm0⟩
  have hhall : cardFin n S ≤ cardFin n NB :=
    G.hall_of_perfectMatchingOut pm0 S hSA
  by_cases heq : cardFin n S = cardFin n NB
  · let X : V n → Prop := fun x => match x with | .inl a => S a | .inr b => NB b
    have hXsub : ∀ x, X x → VInPart UA UB x := by
      intro x hx
      cases x with
      | inl a => exact hSA a hx
      | inr b => exact hx.1
    have hXne : ∃ x, X x := by
      rcases cardFin_pos_iff.mp (by omega : 0 < cardFin n S) with ⟨a, ha⟩
      exact ⟨.inl a, ha⟩
    have hcomp_ex : ∃ a₁, UA a₁ ∧ ¬ S a₁ := by
      have hc := cardFin_sdiff_add hSA
      have hpos : 0 < cardFin n (fun a => UA a ∧ ¬ S a) := by omega
      exact cardFin_pos_iff.mp hpos
    rcases hcomp_ex with ⟨a₁, ha₁UA, ha₁nS⟩
    have hcompne : ∃ y, VInPart UA UB y ∧ ¬ X y := ⟨.inl a₁, ha₁UA, ha₁nS⟩
    rcases G.exists_edge_crossing_cut hconn hXsub hXne hcompne with
      ⟨u, w, huX, hwU, hwnX, hadj⟩
    have hcross : ∃ b₁ a₂, NB b₁ ∧ UA a₂ ∧ ¬ S a₂ ∧ G.adjAB a₂ b₁ := by
      cases u with
      | inl a =>
        cases w with
        | inl _ => exact False.elim hadj
        | inr b =>
          exfalso
          exact hwnX ⟨hwU, a, huX, hadj⟩
      | inr b =>
        cases w with
        | inl a => exact ⟨b, a, huX, hwU, hwnX, hadj⟩
        | inr _ => exact False.elim hadj
    rcases hcross with ⟨b₁, a₂, hb₁NB, ha₂UA, ha₂nS, hadj2⟩
    have hM1 : G.IsMatchingIn UA UB [(a₂, b₁)] := by
      refine ⟨List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
        List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
      intro e he
      simp at he
      subst he
      exact ⟨ha₂UA, hb₁NB.1, hadj2⟩
    rcases h1ext.2 [(a₂, b₁)] rfl hM1 with ⟨pm1, hpm1⟩
    have hpm_eq : pm1.mate a₂ = b₁ := hpm1 (a₂, b₁) List.mem_cons_self
    have hle_lt : cardFin n S ≤ cardFin n (fun b => NB b ∧ b ≠ b₁) := by
      apply cardFin_le_of_inj pm1.mate S (fun b => NB b ∧ b ≠ b₁)
      · intro a ha
        have hp := pm1.adj a (hSA a ha)
        have hne : pm1.mate a ≠ b₁ := fun hme =>
          ha₂nS ((pm1.inj a a₂ (hSA a ha) ha₂UA (hme.trans hpm_eq.symm)) ▸ ha)
        exact ⟨⟨hp.1, a, ha, hp.2⟩, hne⟩
      · intro x hx y hy hxy
        exact pm1.inj x y (hSA x hx) (hSA y hy) hxy
    have hlt_NB : cardFin n (fun b => NB b ∧ b ≠ b₁) < cardFin n NB := by
      apply cardFin_strict_mono
      · intro b hb; exact hb.1
      · exact ⟨b₁, fun h => h.2 rfl, hb₁NB⟩
    dsimp only [NB] at *
    omega
  · dsimp only [NB] at *
    omega

theorem plummer_base_one_B (G : BipGraph n) {UA UB : Fin n → Prop}
    (hconn : G.ConnectedIn (VInPart UA UB))
    (h1ext : G.IsMExtendableIn UA UB 1)
    (T : Fin n → Prop) (hTB : ∀ b, T b → UB b)
    (hTpos : 1 ≤ cardFin n T) (hTle : cardFin n T + 1 ≤ cardFin n UB) :
    cardFin n T + 1 ≤ cardFin n (fun a => UA a ∧ ∃ b, T b ∧ G.adjAB a b) :=
  G.flip.plummer_base_one (G.connectedIn_vInPart_flip hconn) (G.isMExtendableIn_flip h1ext) T hTB hTpos hTle

/-- Helper: deleting element `a₁` from `UA` drops `cardFin` by 1. -/
theorem cardFin_del_one {P : Fin n → Prop} {a₁ : Fin n} (ha₁ : P a₁) :
    cardFin n (fun a => P a ∧ a ≠ a₁) + 1 = cardFin n P := by
  have hsp := cardFin_add_compl P (fun a => a = a₁)
  have h1 : cardFin n (fun a => P a ∧ a = a₁) = 1 := by
    rw [← cardFin_singleton a₁]
    exact cardFin_congr (fun a => ⟨fun h => h.2, fun heq => ⟨heq ▸ ha₁, heq⟩⟩)
  have h2 : cardFin n (fun a => P a ∧ ¬ (a = a₁)) = cardFin n (fun a => P a ∧ a ≠ a₁) := rfl
  omega

/-- Downward closure to any `r ≤ m` under `2 * m - 1 ≤ |UA|`. -/
theorem isMExtendableIn_le_of_ge {UA UB : Fin n → Prop} (G : BipGraph n) {m r : Nat}
    (hr : 1 ≤ r) (hrm : r ≤ m) (hbal : cardFin n UA = cardFin n UB)
    (hsize : 2 * m - 1 ≤ cardFin n UA)
    (hext : G.IsMExtendableIn UA UB m) :
    G.IsMExtendableIn UA UB r := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases heq : k + 1 = r
    · exact heq ▸ hext
    · have hpred := G.isMExtendableIn_pred_of_ge (by omega) hbal hsize hext
      exact ih (by omega) (by omega) hpred

/-- In any connected `m`-extendable bipartite subgraph with `m ≥ 2` and `2 * m - 1 ≤ |UA|`,
deleting ANY edge `(a₁, b₁)` leaves a connected subgraph. -/
theorem connected_del_edge_of_m_extendable (G : BipGraph n) {UA UB : Fin n → Prop} {m : Nat}
    (hm2 : 2 ≤ m) (hconn : G.ConnectedIn (VInPart UA UB)) (hbal : cardFin n UA = cardFin n UB)
    (hsize : 2 * m - 1 ≤ cardFin n UA)
    (hext : G.IsMExtendableIn UA UB m)
    {a₁ b₁ : Fin n} (ha₁ : UA a₁) (hb₁ : UB b₁) (hadj : G.adjAB a₁ b₁) :
    G.ConnectedIn (VInPart (fun a => UA a ∧ a ≠ a₁) (fun b => UB b ∧ b ≠ b₁)) := by
  let UA' : Fin n → Prop := fun a => UA a ∧ a ≠ a₁
  let UB' : Fin n → Prop := fun b => UB b ∧ b ≠ b₁
  have hUA' : cardFin n UA' + 1 = cardFin n UA := cardFin_del_one ha₁
  have hUB' : cardFin n UB' + 1 = cardFin n UB := cardFin_del_one hb₁
  have hUA'_ge : 2 ≤ cardFin n UA' := by omega
  rcases cardFin_pos_iff.mp (by omega : 0 < cardFin n UA') with ⟨a_rep, ha_rep⟩
  refine ⟨⟨.inl a_rep, ha_rep⟩, ?_⟩
  rcases G.exists_componentDecomp (VInPart UA' UB') (fun _ => False) with ⟨r, ⟨cd⟩⟩
  have hcover : ∀ y, VInPart UA' UB' y → ∃ i : Fin r, cd.CompPiece i y :=
    fun y hy => cd.cover y ⟨hy, False.elim⟩
  have hext_del := G.isMExtendableIn_del_edge (by omega) hbal hsize ha₁ hb₁ hadj hext
  rcases hext_del.1 with ⟨pm_del⟩
  have hdel_bal : ∀ i : Fin r,
      cardFin n (fun a => cd.CompPiece i (.inl a)) = cardFin n (fun b => cd.CompPiece i (.inr b)) := by
    intro i
    have hDR : ∀ x, cd.CompPiece i x → VInPart UA' UB' x :=
      fun x hx => (G.compOf_subset hx).1
    have hA := G.no_pm_of_isolated_imbalance_A pm_del hDR
      (fun a b ha hb hadj' => G.compOf_closed ha hb False.elim hadj')
    have hB := G.no_pm_of_isolated_imbalance_B pm_del hDR
      (fun b a hb ha hadj' => G.compOf_closed hb ha False.elim hadj')
    omega
  by_cases hr1 : r = 1
  · intro x y hx hy
    rcases hcover x hx with ⟨ix, hix⟩
    rcases hcover y hy with ⟨iy, hiy⟩
    have hieq : ix = iy := Fin.ext (by omega)
    subst hieq
    exact G.reachIn_mono (fun z hz => hz.1) (G.compOf_trans (G.compOf_symm hix) hiy)
  · rcases hcover (.inl a_rep) ha_rep with ⟨i_any, _⟩
    have hr_pos : 0 < r := Fin.pos i_any
    have hr2 : 2 ≤ r := by omega
    let i0 : Fin r := ⟨0, by omega⟩
    let i1 : Fin r := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := fun h => by
      have hv : (0 : Nat) = 1 := congrArg Fin.val h
      omega
    have h1ext : G.IsMExtendableIn UA UB 1 :=
      G.isMExtendableIn_one_of_ge (by omega) hbal hsize hext
    have h2ext : G.IsMExtendableIn UA UB 2 :=
      isMExtendableIn_le_of_ge G (r := 2) (by omega) hm2 hbal hsize hext
    have hcomp_pos : ∀ i : Fin r, 1 ≤ cardFin n (fun a => cd.CompPiece i (.inl a)) := by
      intro i
      rcases cd.piece_nonempty i with ⟨w, hw⟩
      have hb_eq := hdel_bal i
      cases w with
      | inl a => exact cardFin_pos_iff.mpr ⟨a, hw⟩
      | inr b =>
        have hp : 0 < cardFin n (fun b' => cd.CompPiece i (.inr b')) := cardFin_pos_iff.mpr ⟨b, hw⟩
        omega
    have hpiece_le_UA : ∀ i : Fin r,
        cardFin n (fun a => cd.CompPiece i (.inl a)) + 1 ≤ cardFin n UA := by
      intro i
      let j : Fin r := if i = i0 then i1 else i0
      have hji : j ≠ i := by
        by_cases h : i = i0
        · simp [j, h]; exact hi01.symm
        · simp [j, h]; exact Ne.symm h
      have hdisj_ij : cardFin n (fun a => cd.CompPiece i (.inl a) ∨ cd.CompPiece j (.inl a)) =
          cardFin n (fun a => cd.CompPiece i (.inl a)) +
          cardFin n (fun a => cd.CompPiece j (.inl a)) :=
        cardFin_union_disjoint (fun a ⟨hi, hj⟩ => hji (cd.piece_disjoint hj hi))
      have hsub_UA' : cardFin n (fun a => cd.CompPiece i (.inl a) ∨ cd.CompPiece j (.inl a)) ≤
          cardFin n UA' := by
        apply cardFin_mono
        rintro a (ha | ha) <;> exact (G.compOf_subset ha).1
      have hj_pos := hcomp_pos j
      dsimp only [UA'] at *
      omega
    have hx_ex : ∃ x : Fin n, cd.CompPiece i0 (.inl x) ∧ G.adjAB x b₁ := by
      let S₀ : Fin n → Prop := fun a => cd.CompPiece i0 (.inl a)
      have hSA : ∀ a, S₀ a → UA a := fun a ha => (G.compOf_subset ha).1.1
      have hexp := G.plummer_base_one hconn h1ext S₀ hSA (hcomp_pos i0) (hpiece_le_UA i0)
      exact Classical.byContradiction fun hnone => by
        have hsub : cardFin n (fun b => UB b ∧ ∃ a, S₀ a ∧ G.adjAB a b) ≤
            cardFin n (fun b => cd.CompPiece i0 (.inr b)) := by
          apply cardFin_mono
          rintro b ⟨hbUB, a, haS, hadj'⟩
          have hneb₁ : b ≠ b₁ := fun heq => hnone ⟨a, haS, heq ▸ hadj'⟩
          have hzU : VInPart UA' UB' (.inr b) := ⟨hbUB, hneb₁⟩
          rcases cd.piece_closed i0 haS hzU ((G.adj_inl_inr a b).mpr hadj') with hf | hcomp
          · exact False.elim hf
          · exact hcomp
        have hbal0 := hdel_bal i0
        dsimp only [S₀] at *
        omega
    have hy_ex : ∃ y : Fin n, cd.CompPiece i1 (.inr y) ∧ G.adjAB a₁ y := by
      let T₁ : Fin n → Prop := fun b => cd.CompPiece i1 (.inr b)
      have hTB : ∀ b, T₁ b → UB b := fun b hb => (G.compOf_subset hb).1.1
      have hTpos : 1 ≤ cardFin n T₁ := by
        have hp1 := hcomp_pos i1
        have hb1 := hdel_bal i1
        dsimp only [T₁] at *
        omega
      have hTle : cardFin n T₁ + 1 ≤ cardFin n UB := by
        have hp2 := hpiece_le_UA i1
        have hb1 := hdel_bal i1
        dsimp only [T₁] at *
        omega
      have hexp := G.plummer_base_one_B hconn h1ext T₁ hTB hTpos hTle
      exact Classical.byContradiction fun hnone => by
        have hsub : cardFin n (fun a => UA a ∧ ∃ b, T₁ b ∧ G.adjAB a b) ≤
            cardFin n (fun a => cd.CompPiece i1 (.inl a)) := by
          apply cardFin_mono
          rintro a ⟨haUA, b, hbT, hadj'⟩
          have hnea₁ : a ≠ a₁ := fun heq => hnone ⟨b, hbT, heq ▸ hadj'⟩
          have hzU : VInPart UA' UB' (.inl a) := ⟨haUA, hnea₁⟩
          rcases cd.piece_closed i1 hbT hzU ((G.adj_inr_inl b a).mpr hadj') with hf | hcomp
          · exact False.elim hf
          · exact hcomp
        have hbal1 := hdel_bal i1
        dsimp only [T₁] at *
        omega
    rcases hx_ex with ⟨x, hx0, hxb₁⟩
    rcases hy_ex with ⟨y, hy1, ha₁y⟩
    have hxUA' := (G.compOf_subset hx0).1
    have hyUB' := (G.compOf_subset hy1).1
    have hx_ne : x ≠ a₁ := hxUA'.2
    have hy_ne : y ≠ b₁ := hyUB'.2
    let M₂ : List (Fin n × Fin n) := [(x, b₁), (a₁, y)]
    have hM₂ : G.IsMatchingIn UA UB M₂ := by
      refine ⟨?_, ?_, ?_⟩
      · simp [M₂, List.nodup_cons, hx_ne]
      · simp [M₂, List.nodup_cons, Ne.symm hy_ne]
      · intro e he
        simp [M₂] at he
        rcases he with rfl | rfl
        · exact ⟨hxUA'.1, hb₁, hxb₁⟩
        · exact ⟨ha₁, hyUB'.1, ha₁y⟩
    rcases h2ext.2 M₂ rfl hM₂ with ⟨pm, hpm⟩
    have hpm_x : pm.mate x = b₁ := hpm (x, b₁) List.mem_cons_self
    have hpm_a₁ : pm.mate a₁ = y := hpm (a₁, y) (List.mem_cons_of_mem _ List.mem_cons_self)
    let R : V n → Prop := fun z =>
      VInPart UA UB z ∧ z ≠ .inl x ∧ z ≠ .inr b₁ ∧ z ≠ .inl a₁ ∧ z ≠ .inr y
    let pmR : G.PerfectMatchingOut R := {
      mate := pm.mate
      adj := fun a ⟨ha, hnx, _, hna₁, _⟩ => by
        have hp := pm.adj a ha
        have ha' : a ≠ x := fun h => hnx (congrArg Sum.inl h)
        have ha₁' : a ≠ a₁ := fun h => hna₁ (congrArg Sum.inl h)
        have hnb₁ : pm.mate a ≠ b₁ := fun h =>
          ha' (pm.inj a x ha hxUA'.1 (h.trans hpm_x.symm))
        have hny : pm.mate a ≠ y := fun h =>
          ha₁' (pm.inj a a₁ ha ha₁ (h.trans hpm_a₁.symm))
        refine ⟨⟨hp.1, Sum.inl_ne_inr.symm, fun h => hnb₁ (Sum.inr.inj h),
          Sum.inl_ne_inr.symm, fun h => hny (Sum.inr.inj h)⟩, hp.2⟩
      inj := fun x₁ x₂ h1 h2 => pm.inj x₁ x₂ h1.1 h2.1
      surj := fun b ⟨hb, _, hnb₁, _, hny⟩ => by
        rcases pm.surj b hb with ⟨a, ha, hmate⟩
        have hb₁' : b ≠ b₁ := fun h => hnb₁ (congrArg Sum.inr h)
        have hy' : b ≠ y := fun h => hny (congrArg Sum.inr h)
        have hnx : a ≠ x := fun h => hb₁' (by rw [← hmate, h, hpm_x])
        have hna₁ : a ≠ a₁ := fun h => hy' (by rw [← hmate, h, hpm_a₁])
        exact ⟨a, ⟨ha, fun h => hnx (Sum.inl.inj h), Sum.inl_ne_inr,
          fun h => hna₁ (Sum.inl.inj h), Sum.inl_ne_inr⟩, hmate⟩
    }
    let D : V n → Prop := fun z => cd.CompPiece i0 z ∧ z ≠ .inl x
    have hDR : ∀ z, D z → R z := by
      rintro z ⟨hz0, hznx⟩
      have hzsub := (G.compOf_subset hz0).1
      refine ⟨?_, hznx, ?_, ?_, ?_⟩
      · cases z with
        | inl a => exact hzsub.1
        | inr b => exact hzsub.1
      · intro h; rw [h] at hzsub; exact hzsub.2 rfl
      · intro h; rw [h] at hzsub; exact hzsub.2 rfl
      · intro h; rw [h] at hz0
        exact hi01 (cd.piece_disjoint hz0 hy1)
    have hclosed : ∀ b a, D (.inr b) → R (.inl a) → G.adjAB a b → D (.inl a) := by
      rintro b a ⟨hb0, _⟩ ⟨haUA, hax, _, haa₁, _⟩ hadj'
      have haa₁' : a ≠ a₁ := fun h => haa₁ (congrArg Sum.inl h)
      have haUA' : VInPart UA' UB' (.inl a) := ⟨haUA, haa₁'⟩
      rcases cd.piece_closed i0 hb0 haUA' (G.adj_symm hadj') with hf | hc
      · exact False.elim hf
      · exact ⟨hc, hax⟩
    have himb := G.no_pm_of_isolated_imbalance_B pmR hDR hclosed
    have hDA : cardFin n (fun a => D (.inl a)) + 1 =
        cardFin n (fun a => cd.CompPiece i0 (.inl a)) := by
      have hcongr : cardFin n (fun a => D (.inl a)) =
          cardFin n (fun a => cd.CompPiece i0 (.inl a) ∧ a ≠ x) :=
        cardFin_congr (fun a => ⟨fun h => ⟨h.1, fun ha => h.2 (congrArg Sum.inl ha)⟩,
          fun h => ⟨h.1, fun ha => h.2 (Sum.inl.inj ha)⟩⟩)
      rw [hcongr]
      exact cardFin_del_one hx0
    have hDB : cardFin n (fun b => D (.inr b)) =
        cardFin n (fun b => cd.CompPiece i0 (.inr b)) :=
      cardFin_congr (fun b => ⟨fun h => h.1, fun h => ⟨h, Sum.inl_ne_inr.symm⟩⟩)
    have hbal0 := hdel_bal i0
    omega

/-- **Lemma 6.0 (Plummer's `+m` Expansion Criterion)** over balanced subgraphs `(UA, UB)`
assuming `2 * m - 1 ≤ |UA|` (holds automatically for all `m = 2` braces with `n ≥ 3`,
and for all steps of Theorem 6.1 under `δ ≥ 2m`). -/
theorem plummer_expansion_in (G : BipGraph n) :
    ∀ m : Nat, 1 ≤ m →
      ∀ {UA UB : Fin n → Prop},
        G.ConnectedIn (VInPart UA UB) →
        cardFin n UA = cardFin n UB →
        m + 1 ≤ cardFin n UA →
        2 * m - 1 ≤ cardFin n UA →
        G.IsMExtendableIn UA UB m →
        ∀ S : Fin n → Prop,
          (∀ a, S a → UA a) →
          1 ≤ cardFin n S →
          cardFin n S + m ≤ cardFin n UA →
          cardFin n S + m ≤ cardFin n (fun b => UB b ∧ ∃ a, S a ∧ G.adjAB a b) := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    intro UA UB hconn hbal hm1 hsize hext S hSA hSpos hSle
    by_cases hk0 : k = 0
    · subst hk0
      exact G.plummer_base_one hconn hext S hSA hSpos hSle
    · have hk1 : 1 ≤ k := by omega
      let NB : Fin n → Prop := fun b => UB b ∧ ∃ a, S a ∧ G.adjAB a b
      exact Classical.byContradiction fun hbad => by
        change ¬ (cardFin n S + (k + 1) ≤ cardFin n NB) at hbad
        have hNB_le : cardFin n NB ≤ cardFin n S + k := by omega
        have hlt_UA : cardFin n NB < cardFin n UA := by omega
        let X : V n → Prop := fun x => match x with | .inl a => S a | .inr b => NB b
        have hXsub : ∀ x, X x → VInPart UA UB x := by
          intro x hx
          cases x with
          | inl a => exact hSA a hx
          | inr b => exact hx.1
        have hXne : ∃ x, X x := by
          rcases cardFin_pos_iff.mp (by omega : 0 < cardFin n S) with ⟨a, ha⟩
          exact ⟨.inl a, ha⟩
        have hcomp_ex : ∃ a₀, UA a₀ ∧ ¬ S a₀ := by
          have hc := cardFin_sdiff_add hSA
          have hpos : 0 < cardFin n (fun a => UA a ∧ ¬ S a) := by omega
          exact cardFin_pos_iff.mp hpos
        rcases hcomp_ex with ⟨a₀, ha₀UA, ha₀nS⟩
        rcases G.exists_edge_crossing_cut hconn hXsub hXne ⟨.inl a₀, ha₀UA, ha₀nS⟩ with
          ⟨u, w, huX, hwU, hwnX, hadj⟩
        have hcross : ∃ a₁ b₁, UA a₁ ∧ ¬ S a₁ ∧ NB b₁ ∧ G.adjAB a₁ b₁ := by
          cases u with
          | inl a =>
            cases w with
            | inl _ => exact False.elim hadj
            | inr b => exact False.elim (hwnX ⟨hwU, a, huX, hadj⟩)
          | inr b =>
            cases w with
            | inl a => exact ⟨a, b, hwU, hwnX, huX, hadj⟩
            | inr _ => exact False.elim hadj
        rcases hcross with ⟨a₁, b₁, ha₁UA, ha₁nS, hb₁NB, hadj1⟩
        let UA' : Fin n → Prop := fun a => UA a ∧ a ≠ a₁
        let UB' : Fin n → Prop := fun b => UB b ∧ b ≠ b₁
        have hUA' : cardFin n UA' + 1 = cardFin n UA := cardFin_del_one ha₁UA
        have hUB' : cardFin n UB' + 1 = cardFin n UB := cardFin_del_one hb₁NB.1
        have hconn' := G.connected_del_edge_of_m_extendable (by omega) hconn hbal hsize hext ha₁UA hb₁NB.1 hadj1
        have hext' := G.isMExtendableIn_del_edge (by omega) hbal hsize ha₁UA hb₁NB.1 hadj1 hext
        have hSA' : ∀ a, S a → UA' a := fun a ha => ⟨hSA a ha, fun heq => ha₁nS (heq ▸ ha)⟩
        have hih := ih hk1 hconn' (by omega : cardFin n UA' = cardFin n UB')
          (by omega : k + 1 ≤ cardFin n UA') (by omega : 2 * k - 1 ≤ cardFin n UA')
          hext' S hSA' hSpos (by omega : cardFin n S + k ≤ cardFin n UA')
        let NB' : Fin n → Prop := fun b => UB' b ∧ ∃ a, S a ∧ G.adjAB a b
        have hNB_del : cardFin n (fun b => NB b ∧ b ≠ b₁) + 1 = cardFin n NB :=
          cardFin_del_one hb₁NB
        have hsub : cardFin n NB' ≤ cardFin n (fun b => NB b ∧ b ≠ b₁) := by
          apply cardFin_mono
          rintro b ⟨hbUB', a, haS, hadj'⟩
          exact ⟨⟨hbUB'.1, a, haS, hadj'⟩, hbUB'.2⟩
        dsimp only [NB, NB', UA', UB'] at *
        omega

/-- **Lemma 6.0 (Plummer's `+m` Expansion Criterion)** on the full bipartite graph (`A`-side). -/
theorem lemma_6_0_plummer_expansion (G : BipGraph n) {m : Nat}
    (hm : 1 ≤ m) (hconn : G.IsConnected)
    (hm1 : m + 1 ≤ n) (hsize : 2 * m - 1 ≤ n) (hext : G.IsMExtendable m)
    (S : Fin n → Prop) (hSpos : 1 ≤ cardFin n S) (hSle : cardFin n S + m ≤ n) :
    cardFin n S + m ≤ cardFin n (fun b => ∃ a, S a ∧ G.adjAB a b) := by
  have hconn' : G.ConnectedIn (VInPart (fun _ => True) (fun _ => True)) := by
    refine ⟨?_, ?_⟩
    · rcases hconn.1 with ⟨x, _⟩; refine ⟨x, by cases x <;> trivial⟩
    · intro x y _ _
      exact G.reachIn_mono (fun z _ => by cases z <;> trivial) (hconn.2 x y trivial trivial)
  have hbal : cardFin n (fun _ : Fin n => True) = cardFin n (fun _ : Fin n => True) := rfl
  have htrue : cardFin n (fun _ : Fin n => True) = n := cardFin_true n
  have hres := G.plummer_expansion_in m hm hconn' hbal (by omega) (by omega) hext S
    (fun _ _ => trivial) hSpos (by omega)
  simpa using hres

/-- Symmetric `+m` expansion criterion on `B`-side via `G.flip`. -/
theorem lemma_6_0_plummer_expansion_B (G : BipGraph n) {m : Nat}
    (hm : 1 ≤ m) (hconn : G.IsConnected)
    (hm1 : m + 1 ≤ n) (hsize : 2 * m - 1 ≤ n) (hext : G.IsMExtendable m)
    (T : Fin n → Prop) (hTpos : 1 ≤ cardFin n T) (hTle : cardFin n T + m ≤ n) :
    cardFin n T + m ≤ cardFin n (fun a => ∃ b, T b ∧ G.adjAB a b) := by
  have hconn' : G.flip.IsConnected := by
    have h0 := G.connectedIn_flip hconn
    refine ⟨⟨flipV (Classical.choose hconn.1), trivial⟩, fun x y _ _ => ?_⟩
    exact G.flip.reachIn_mono (fun _ _ => trivial) (h0.2 x y trivial trivial)
  exact G.flip.lemma_6_0_plummer_expansion hm hconn' hm1 hsize (G.isMExtendableIn_flip hext) T hTpos hTle

end PlummerLemma

section ConnectivityLifting
variable {n : Nat}

/-- Partition sum over vertex cut `T` + its components on sides `A` and `B`. -/
theorem cut_partition_card_A (G : BipGraph n) {T : V n → Prop} {r : Nat}
    (cd : G.ComponentDecomp (fun _ => True) T r) :
    cardFin n (fun a => T (.inl a)) +
      finSum r (fun i => cardFin n (fun a => cd.CompPiece i (.inl a))) = n := by
  have hdisj : ∀ a, ∀ i j : Fin r, cd.CompPiece i (.inl a) → cd.CompPiece j (.inl a) → i = j :=
    fun _ _ _ hi hj => cd.piece_disjoint hi hj
  have hsum : finSum r (fun i => listCard (List.finRange n) (fun a => True ∧ cd.CompPiece i (.inl a))) =
      listCard (List.finRange n) (fun a => True ∧ ∃ i : Fin r, cd.CompPiece i (.inl a)) :=
    finSum_card_disjoint (List.finRange n) (fun _ => True) r
      (fun i a => cd.CompPiece i (.inl a)) (fun a _ => hdisj a)
  have hsum' : finSum r (fun i => cardFin n (fun a => cd.CompPiece i (.inl a))) =
      cardFin n (fun a => ∃ i : Fin r, cd.CompPiece i (.inl a)) := by
    calc finSum r (fun i => cardFin n (fun a => cd.CompPiece i (.inl a)))
      _ = finSum r (fun i => listCard (List.finRange n) (fun a => True ∧ cd.CompPiece i (.inl a))) :=
          finSum_congr (fun i => listCard_congr (fun a _ => by simp))
      _ = listCard (List.finRange n) (fun a => True ∧ ∃ i : Fin r, cd.CompPiece i (.inl a)) := hsum
      _ = cardFin n (fun a => ∃ i : Fin r, cd.CompPiece i (.inl a)) :=
          listCard_congr (fun a _ => by simp)
  rw [hsum']
  have hc := cardFin_compl (fun a => T (.inl a))
  have heq : cardFin n (fun a => ¬ T (.inl a)) =
      cardFin n (fun a => ∃ i : Fin r, cd.CompPiece i (.inl a)) := by
    apply cardFin_congr
    intro a
    constructor
    · intro hnt
      rcases cd.cover (.inl a) ⟨trivial, hnt⟩ with ⟨i, hi⟩
      exact ⟨i, hi⟩
    · rintro ⟨i, hi⟩
      exact (G.compOf_subset hi).2
  omega

theorem cut_partition_card_B (G : BipGraph n) {T : V n → Prop} {r : Nat}
    (cd : G.ComponentDecomp (fun _ => True) T r) :
    cardFin n (fun b => T (.inr b)) +
      finSum r (fun i => cardFin n (fun b => cd.CompPiece i (.inr b))) = n := by
  have hdisj : ∀ b, ∀ i j : Fin r, cd.CompPiece i (.inr b) → cd.CompPiece j (.inr b) → i = j :=
    fun _ _ _ hi hj => cd.piece_disjoint hi hj
  have hsum := finSum_card_disjoint (List.finRange n) (fun _ => True) r
    (fun i b => cd.CompPiece i (.inr b)) (fun b _ => hdisj b)
  have hsum' : finSum r (fun i => cardFin n (fun b => cd.CompPiece i (.inr b))) =
      cardFin n (fun b => ∃ i : Fin r, cd.CompPiece i (.inr b)) := by
    calc finSum r (fun i => cardFin n (fun b => cd.CompPiece i (.inr b)))
      _ = finSum r (fun i => listCard (List.finRange n) (fun b => True ∧ cd.CompPiece i (.inr b))) :=
          finSum_congr (fun i => listCard_congr (fun b _ => by simp))
      _ = listCard (List.finRange n) (fun b => True ∧ ∃ i : Fin r, cd.CompPiece i (.inr b)) := hsum
      _ = cardFin n (fun b => ∃ i : Fin r, cd.CompPiece i (.inr b)) :=
          listCard_congr (fun b _ => by simp)
  rw [hsum']
  have hc := cardFin_compl (fun b => T (.inr b))
  have heq : cardFin n (fun b => ¬ T (.inr b)) =
      cardFin n (fun b => ∃ i : Fin r, cd.CompPiece i (.inr b)) := by
    apply cardFin_congr
    intro b
    constructor
    · intro hnt
      rcases cd.cover (.inr b) ⟨trivial, hnt⟩ with ⟨i, hi⟩
      exact ⟨i, hi⟩
    · rintro ⟨i, hi⟩
      exact (G.compOf_subset hi).2
  omega

private theorem connectivity_lifting_aux (G : BipGraph n) {m : Nat} (hm : 1 ≤ m)
    (hconn : G.IsConnected) (hext : G.IsMExtendable m) (hdeg : G.MinDegAtLeast (2 * m))
    {T : V n → Prop} (hcut : G.IsVertexCut T) (hle : cardV n T ≤ 2 * m - 1)
    (hbalT : cardFin n (fun b => T (.inr b)) ≤ cardFin n (fun a => T (.inl a))) : False := by
  let tA := cardFin n (fun a => T (.inl a))
  let tB := cardFin n (fun b => T (.inr b))
  have ht_sum : tA + tB = cardV n T := (cardV_eq_add T).symm
  have htB_le : tB ≤ m - 1 := by omega
  have hn_ge : 2 * m ≤ n := by
    rcases hconn.1 with ⟨v0, _⟩
    have hv : 2 * m ≤ G.deg v0 := hdeg v0
    have hvn := G.deg_le_n v0
    omega
  rcases G.exists_componentDecomp (fun _ => True) T with ⟨r, ⟨cd⟩⟩
  have hr2 : 2 ≤ r := ComponentDecomp.two_le_of_cut G cd hcut
  let a : Fin r → Nat := fun i => cardFin n (fun x => cd.CompPiece i (.inl x))
  let b : Fin r → Nat := fun i => cardFin n (fun y => cd.CompPiece i (.inr y))
  have ha_pos : ∀ i : Fin r, 1 ≤ a i := by
    intro i
    rcases cd.piece_nonempty i with ⟨w, hw⟩
    cases w with
    | inl x => exact cardFin_pos_iff.mpr ⟨x, hw⟩
    | inr y =>
      have hdy : 2 * m ≤ cardFin n (fun x => G.adjAB x y) := by
        simpa [deg_inr, degB] using hdeg (.inr y)
      have hex_a : ∃ x : Fin n, ¬ T (.inl x) ∧ G.adjAB x y := by
        exact Classical.byContradiction fun hnone => by
          have hsub : cardFin n (fun x => G.adjAB x y) ≤ tA := by
            apply cardFin_mono
            intro x hadj
            exact Classical.byContradiction fun hnt => hnone ⟨x, hnt, hadj⟩
          omega
      rcases hex_a with ⟨x, hnt, hadj⟩
      rcases cd.piece_closed i hw trivial ((G.adj_inr_inl y x).mpr hadj) with hT | hc
      · exact False.elim (hnt hT)
      · exact cardFin_pos_iff.mpr ⟨x, hc⟩
  have hb_ge : ∀ i : Fin r, 2 * m ≤ b i + tB := by
    intro i
    rcases cardFin_pos_iff.mp (by have := ha_pos i; omega : 0 < a i) with ⟨x, hx⟩
    have hdx : 2 * m ≤ cardFin n (fun y => G.adjAB x y) := by
      simpa [deg_inl, degA] using hdeg (.inl x)
    have hsub : cardFin n (fun y => G.adjAB x y) ≤
        cardFin n (fun y => cd.CompPiece i (.inr y) ∨ T (.inr y)) := by
      apply cardFin_mono
      intro y hadj
      rcases cd.piece_closed i hx trivial ((G.adj_inl_inr x y).mpr hadj) with hT | hc
      · exact Or.inr hT
      · exact Or.inl hc
    have hdisj := cardFin_union_disjoint (P := fun y => cd.CompPiece i (.inr y))
      (Q := fun y => T (.inr y)) (fun y ⟨hc, hT⟩ => (G.compOf_subset hc).2 hT)
    dsimp only [b, tB] at *
    omega
  have hb_ge_m1 : ∀ i : Fin r, m + 1 ≤ b i := fun i => by have := hb_ge i; omega
  have hpartA := G.cut_partition_card_A cd
  have hpartB := G.cut_partition_card_B cd
  have ha_le : ∀ i : Fin r, a i + m ≤ n := by
    intro i
    let j : Fin r := if h : i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hji : j ≠ i := by
      by_cases h : i.1 = 0
      · simp only [j, h, dite_true]; intro heq; have : (1 : Nat) = i.1 := Fin.ext_iff.mp heq; omega
      · simp only [j, h, dite_false]; intro heq; have : (0 : Nat) = i.1 := Fin.ext_iff.mp heq; omega
    have hb_disj : b i + b j ≤ n := by
      have hu := cardFin_union_disjoint (P := fun y => cd.CompPiece i (.inr y))
        (Q := fun y => cd.CompPiece j (.inr y)) (fun y ⟨hi, hj⟩ => hji (cd.piece_disjoint hj hi))
      have hle' := cardFin_le_n (fun y => cd.CompPiece i (.inr y) ∨ cd.CompPiece j (.inr y))
      dsimp only [b] at *
      omega
    have hbj := hb_ge_m1 j
    have hbi := hb_ge_m1 i
    have ha_disj : a i + a j ≤ n := by
      have hu := cardFin_union_disjoint (P := fun x => cd.CompPiece i (.inl x))
        (Q := fun x => cd.CompPiece j (.inl x)) (fun x ⟨hi, hj⟩ => hji (cd.piece_disjoint hj hi))
      have hle' := cardFin_le_n (fun x => cd.CompPiece i (.inl x) ∨ cd.CompPiece j (.inl x))
      dsimp only [a] at *
      omega
    by_cases hlt : a i + m ≤ n
    · exact hlt
    · have haj_lt : a j < m := by omega
      have hexpB := G.lemma_6_0_plummer_expansion_B hm hconn (by omega) (by omega) hext
        (fun y => cd.CompPiece j (.inr y)) (by dsimp only [b] at hbj ⊢; omega) (by dsimp only [b] at hb_disj hbi ⊢; omega)
      have hNB : cardFin n (fun x => ∃ y, cd.CompPiece j (.inr y) ∧ G.adjAB x y) ≤ a j + tA := by
        have hsub : cardFin n (fun x => ∃ y, cd.CompPiece j (.inr y) ∧ G.adjAB x y) ≤
            cardFin n (fun x => cd.CompPiece j (.inl x) ∨ T (.inl x)) := by
          apply cardFin_mono
          rintro x ⟨y, hy, hadj⟩
          rcases cd.piece_closed j hy trivial ((G.adj_inr_inl y x).mpr hadj) with hT | hc
          · exact Or.inr hT
          · exact Or.inl hc
        have hdisj := cardFin_union_disjoint (P := fun x => cd.CompPiece j (.inl x))
          (Q := fun x => T (.inl x)) (fun x ⟨hc, hT⟩ => (G.compOf_subset hc).2 hT)
        dsimp only [a, tA] at *
        omega
      have hbj_lo := hb_ge j
      dsimp only [a, b, tA, tB] at *
      omega
  have hstep3 : ∀ i : Fin r, a i + (m - tB) ≤ b i := by
    intro i
    have hexp := G.lemma_6_0_plummer_expansion hm hconn (by omega) (by omega) hext
      (fun x => cd.CompPiece i (.inl x)) (ha_pos i) (ha_le i)
    have hNB : cardFin n (fun y => ∃ x, cd.CompPiece i (.inl x) ∧ G.adjAB x y) ≤ b i + tB := by
      have hsub : cardFin n (fun y => ∃ x, cd.CompPiece i (.inl x) ∧ G.adjAB x y) ≤
          cardFin n (fun y => cd.CompPiece i (.inr y) ∨ T (.inr y)) := by
        apply cardFin_mono
        rintro y ⟨x, hx, hadj⟩
        rcases cd.piece_closed i hx trivial ((G.adj_inl_inr x y).mpr hadj) with hT | hc
        · exact Or.inr hT
        · exact Or.inl hc
      have hdisj := cardFin_union_disjoint (P := fun y => cd.CompPiece i (.inr y))
        (Q := fun y => T (.inr y)) (fun y ⟨hc, hT⟩ => (G.compOf_subset hc).2 hT)
      dsimp only [b, tB] at *
      omega
    dsimp only [a, b, tB] at *
    omega
  let d := m - tB
  have hd_pos : 1 ≤ d := by omega
  have hm_eq : m = tB + d := by omega
  have hsum_le : finSum r a + r * d ≤ finSum r b := by
    have hm1 := finSum_mono (r := r) hstep3
    rw [finSum_add r a (fun _ => d), finSum_const r d] at hm1
    exact hm1
  have hr_mul : 2 * d ≤ r * d := Nat.mul_le_mul_right d hr2
  have h2m_le : 2 * m = 2 * tB + 2 * d := by rw [hm_eq, Nat.left_distrib]
  dsimp only [a, b, d, tA, tB] at *
  omega

/-- **Theorem 6.1 (Brace / `m`-Extendable Connectivity Lifting)**:
Every connected `m`-extendable bipartite graph with `m ≥ 1` and `δ(G) ≥ 2m` is `2m`-connected. -/
theorem theorem_6_1_connectivity_lifting (G : BipGraph n) {m : Nat} (hm : 1 ≤ m)
    (hconn : G.IsConnected) (hext : G.IsMExtendable m) (hdeg : G.MinDegAtLeast (2 * m)) :
    ∀ T : V n → Prop, G.IsVertexCut T → 2 * m ≤ cardV n T := by
  intro T hcut
  exact Classical.byContradiction fun hlt => by
    have hle : cardV n T ≤ 2 * m - 1 := by omega
    by_cases hbalT : cardFin n (fun b => T (.inr b)) ≤ cardFin n (fun a => T (.inl a))
    · exact G.connectivity_lifting_aux hm hconn hext hdeg hcut hle hbalT
    · have hconn' : G.flip.IsConnected := by
        have h0 := G.connectedIn_flip hconn
        refine ⟨⟨flipV (Classical.choose hconn.1), trivial⟩, fun x y _ _ => ?_⟩
        exact G.flip.reachIn_mono (fun _ _ => trivial) (h0.2 x y trivial trivial)
      have hext' : G.flip.IsMExtendable m := G.isMExtendableIn_flip hext
      have hdeg' : G.flip.MinDegAtLeast (2 * m) := G.minDegAtLeast_flip hdeg
      have hcut' : G.flip.IsVertexCut (fun z => T (flipV z)) := by
        have h0 := G.isVertexCutIn_flip hcut
        simpa [IsVertexCut] using h0
      have hcard' : cardV n (fun z => T (flipV z)) ≤ 2 * m - 1 := by
        rw [cardV_flip]; exact hle
      have hbalT' : cardFin n (fun b => T (flipV (.inr b))) ≤
          cardFin n (fun a => T (flipV (.inl a))) := by
        change cardFin n (fun b => T (.inl b)) ≤ cardFin n (fun a => T (.inr a))
        omega
      exact G.flip.connectivity_lifting_aux hm hconn' hext' hdeg' hcut' hcard' hbalT'

/-- Minimal-cut existence from any explicit vertex cut `S₀`. -/
theorem exists_connectivity_of_cut (G : BipGraph n) {c : Nat}
    (hmin : ∀ S, G.IsVertexCut S → c ≤ cardV n S)
    {S₀ : V n → Prop} (hS₀ : G.IsVertexCut S₀) :
    ∃ k : Nat, c ≤ k ∧ k ≤ cardV n S₀ ∧ G.HasConnectivity k := by
  have hwell : ∀ m : Nat, (∃ S, G.IsVertexCut S ∧ cardV n S = m) →
      ∃ k : Nat, k ≤ m ∧ G.HasConnectivity k := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      rintro ⟨S, hcut, rfl⟩
      by_cases hex : ∃ S', G.IsVertexCut S' ∧ cardV n S' < cardV n S
      · rcases hex with ⟨S', hS', hlt⟩
        rcases ih (cardV n S') hlt ⟨S', hS', rfl⟩ with ⟨k, hle', hk⟩
        exact ⟨k, Nat.le_trans hle' (Nat.le_of_lt hlt), hk⟩
      · refine ⟨cardV n S, Nat.le_refl _, ?_, ⟨S, fun _ _ => trivial, hcut, rfl⟩⟩
        intro U hU
        exact Classical.byContradiction fun hlt => hex ⟨U, hU, by omega⟩
  rcases hwell (cardV n S₀) ⟨S₀, hS₀, rfl⟩ with ⟨k, hle, hk⟩
  rcases hk.2 with ⟨Sk, _, hSkcut, hSkcard⟩
  have hck : c ≤ k := by rw [← hSkcard]; exact hmin Sk hSkcut
  exact ⟨k, hck, hle, hk⟩

/-- **Corollary 6.1**: Every brace with `δ(G) ≥ 4` is 4-connected, and every `ℓ`-regular brace
(`ℓ ≥ 4`, `G ≠ K_{ℓ,ℓ}`) has connectivity `k` with `4 ≤ k ≤ ℓ`. -/
theorem corollary_6_1_brace_4_connected (G : BipGraph n) {ℓ : Nat}
    (hb : G.IsBrace) (hℓ : 4 ≤ ℓ) (hreg : G.IsRegular ℓ) :
    ∀ T : V n → Prop, G.IsVertexCut T → 4 ≤ cardV n T := by
  have hn4 : 4 ≤ n := by
    rcases hb.1.1 with ⟨v0, _⟩
    have hv := hreg v0
    have hvn := G.deg_le_n v0
    omega
  have hext2 : G.IsMExtendable 2 := G.isBrace_two_extendable_of_n_ge_three hb (by omega)
  exact G.theorem_6_1_connectivity_lifting (by omega : 1 ≤ 2) hb.1 hext2
    (fun v => by rw [hreg v]; omega)

theorem corollary_6_1_brace_connectivity_range (G : BipGraph n) {ℓ : Nat}
    (hb : G.IsBrace) (hℓ : 4 ≤ ℓ) (hreg : G.IsRegular ℓ) (hnotK : ¬ G.IsCompleteBipartite) :
    ∃ k : Nat, 4 ≤ k ∧ k ≤ ℓ ∧ G.HasConnectivity k := by
  have hn : ℓ + 1 ≤ n := G.exists_n_ge_deg_plus_one hreg hnotK
  let a0 : Fin n := ⟨0, by omega⟩
  let a1 : Fin n := ⟨1, by omega⟩
  let S₀ : V n → Prop := fun x => G.adj (.inl a0) x
  have hcut₀ : G.IsVertexCut S₀ := by
    refine ⟨.inl a0, .inl a1, trivial, fun h => h, trivial, fun h => h, ?_⟩
    intro hreach
    have hstay : ∀ {u v : V n}, G.ReachIn (fun z => True ∧ ¬ S₀ z) u v → u = .inl a0 → v = .inl a0 := by
      intro u v hr hu
      induction hr with
      | refl _ => exact hu
      | step _ hz hadj ih =>
        exfalso
        rw [ih] at hadj
        exact hz.2 hadj
    have heq := hstay hreach rfl
    have hval : (a1 : Nat) = a0 := congrArg Fin.val (Sum.inl.inj heq)
    dsimp only [a0, a1] at hval
    omega
  have hS₀_card : cardV n S₀ = ℓ := by simpa [S₀, deg] using hreg (.inl a0)
  have hres := G.exists_connectivity_of_cut (G.corollary_6_1_brace_4_connected hb hℓ hreg) hcut₀
  simpa [hS₀_card] using hres

end ConnectivityLifting
end BipGraph
end GorskyKuske
