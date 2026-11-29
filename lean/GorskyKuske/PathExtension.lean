import GorskyKuske.MinDegAtoms
import GorskyKuske.Menger

/-!
# Universal `k`-Cut Path Extension, Two-Side Cycle Gluing, and One-Sided Atom Cyclability

All results in this module rely only on Lean core axioms (`[propext, Classical.choice, Quot.sound]`):
1. `Embeddings`: bijections `V n ≃ Fin (2 * n)` and `Option (V n) ≃ Fin (2 * n + 1)`, induced
   simple graphs `subSGraph` and `subSGraphWithZ` (adding virtual vertex `z` adjacent only to
   `{x, y}`), plus cycle/path lifting (`simpleCycle_of_subSGraph`, `path_of_subSGraphWithZ_cycle`,
   `single_ear_path`).
2. `universal_k_cut_path_extension`: given a `k`-cut `T = D_other_T`, closed region `D`
   (`|D| ≥ k + 1`), subset `S ⊆ T` (`|S| ≥ 3`) with `x ≠ y ∈ S` and
   `d_D(w) + d_S(w) ≥ |S| - 1` for all `w ∈ S \ {x, y}`, constructs a simple `x`–`y` path in
   `G[D ∪ S]` covering all of `S` (containing at least 3 vertices).
3. `glue_two_side_cycle_balance`: glues two simple `x`–`y` paths `p1 ⊆ C1 ∪ S1` and `p2 ⊆ C2 ∪ S2`
   (`S1 ∩ S2 = {x, y}`, `S1 ∪ S2 = T`) into a conformal cycle and extracts all three exact
   bipartite balance equations relating `|C1 ∩ A|`, `|C1 ∩ B|`, `|S1 ∩ TA|`, `|S1 ∩ TB|`.
4. `atom_one_sided_cyclability_contradiction`: given a one-sided atom `T ⊆ B` with imbalance `c1 ≥ 2`
   and a sorted staircase sequence `xs` of length `c1 + 1` in `T`, covers `xs` by a simple cycle
   in `G[C1 ∪ T]` and refutes cycle-conformality via `theorem_6_6_exact_cut_balance_id` and
   `no_pm_of_isolated_imbalance_B`.
-/

namespace GorskyKuske

open Classical

section Embeddings

def encodeV (n : Nat) : V n → Fin (2 * n)
  | .inl a => ⟨a.1, by omega⟩
  | .inr b => ⟨n + b.1, by omega⟩

def decodeV (n : Nat) : Fin (2 * n) → V n := fun i =>
  if h : i.1 < n then .inl ⟨i.1, h⟩ else .inr ⟨i.1 - n, by omega⟩

theorem decodeV_encodeV (n : Nat) (v : V n) : decodeV n (encodeV n v) = v := by
  cases v with
  | inl a => simp [encodeV, decodeV, a.2]
  | inr b =>
    have hge : ¬ (n + b.1 < n) := by omega
    simp [encodeV, decodeV, hge]

theorem encodeV_decodeV (n : Nat) (i : Fin (2 * n)) : encodeV n (decodeV n i) = i := by
  dsimp only [decodeV]
  split
  · apply Fin.ext; simp [encodeV]
  · rename_i hge
    apply Fin.ext; simp [encodeV]; omega

theorem encodeV_inj (n : Nat) {u v : V n} (h : encodeV n u = encodeV n v) : u = v := by
  have := congrArg (decodeV n) h
  simpa [decodeV_encodeV] using this

theorem decodeV_inj (n : Nat) {i j : Fin (2 * n)} (h : decodeV n i = decodeV n j) : i = j := by
  have := congrArg (encodeV n) h
  simpa [encodeV_decodeV] using this

def liftV (n : Nat) (v : V n) : Fin (2 * n + 1) :=
  ⟨(encodeV n v).1, by omega⟩

def zVert (n : Nat) : Fin (2 * n + 1) := ⟨2 * n, by omega⟩

theorem liftV_inj (n : Nat) {u v : V n} (h : liftV n u = liftV n v) : u = v := by
  have hv : (liftV n u).1 = (liftV n v).1 := congrArg Fin.val h
  exact encodeV_inj n (Fin.ext hv)

theorem liftV_ne_zVert (n : Nat) (v : V n) : liftV n v ≠ zVert n := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [liftV, zVert] at hv
  have hlt := (encodeV n v).2
  omega

theorem zVert_eq_or_liftV (n : Nat) (i : Fin (2 * n + 1)) :
    i = zVert n ∨ ∃ v : V n, i = liftV n v := by
  by_cases hlt : i.1 < 2 * n
  · refine Or.inr ⟨decodeV n ⟨i.1, hlt⟩, Fin.ext ?_⟩
    dsimp only [liftV]
    have he := congrArg Fin.val (encodeV_decodeV n ⟨i.1, hlt⟩)
    exact he.symm
  · exact Or.inl (Fin.ext (by dsimp only [zVert]; omega))

theorem cardFin_encodeV (n : Nat) (P : V n → Prop) :
    cardFin (2 * n) (fun i => P (decodeV n i)) = cardV n P := by
  have h1 : cardFin (2 * n) (fun i => P (decodeV n i)) ≤ cardV n P := by
    change listCard (List.finRange (2 * n)) (fun i => P (decodeV n i)) ≤ listCard (allV n) P
    apply listCard_le_of_inj (List.nodup_finRange (2 * n)) (decodeV n)
    · intro i _ hpi; exact ⟨mem_allV _, hpi⟩
    · intro i _ _ j _ _ hij; exact decodeV_inj n hij
  have h2 : cardV n P ≤ cardFin (2 * n) (fun i => P (decodeV n i)) := by
    change listCard (allV n) P ≤ listCard (List.finRange (2 * n)) (fun i => P (decodeV n i))
    apply listCard_le_of_inj (nodup_allV n) (encodeV n)
    · intro v _ hpv; refine ⟨List.mem_finRange _, ?_⟩; rw [decodeV_encodeV]; exact hpv
    · intro u _ _ v _ _ huv; exact encodeV_inj n huv
  omega

theorem cardFin_succ_eq_z_add_cardV (n : Nat) (U : Fin (2 * n + 1) → Prop) :
    cardFin (2 * n + 1) U = (if U (zVert n) then 1 else 0) + cardV n (fun v => U (liftV n v)) := by
  have hadd := cardFin_add_compl (n := 2 * n + 1) U (fun i => i = zVert n)
  have hz : cardFin (2 * n + 1) (fun i => U i ∧ i = zVert n) = if U (zVert n) then 1 else 0 := by
    by_cases h : U (zVert n)
    · simp only [h, ite_true]
      exact (cardFin_congr (fun i => ⟨fun hi => hi.2, fun hi => ⟨hi ▸ h, hi⟩⟩)).trans
        (cardFin_singleton (zVert n))
    · simp only [h, ite_false]
      exact (cardFin_congr (fun i => ⟨fun ⟨hu, hi⟩ => h (hi ▸ hu), fun hf => False.elim hf⟩)).trans
        (cardFin_false (2 * n + 1))
  have hrest : cardFin (2 * n + 1) (fun i => U i ∧ i ≠ zVert n) = cardV n (fun v => U (liftV n v)) := by
    by_cases hn0 : n = 0
    · subst hn0
      have hnone : ∀ i : Fin (2 * 0 + 1), ¬ (U i ∧ i ≠ zVert 0) := fun i ⟨_, hne⟩ =>
        hne (Fin.ext (by dsimp only [zVert]; omega))
      have h0_fin : cardFin (2 * 0 + 1) (fun i => U i ∧ i ≠ zVert 0) = 0 :=
        cardFin_eq_zero_iff.mpr hnone
      have h0_v : cardV 0 (fun v => U (liftV 0 v)) = 0 := by
        apply cardV_eq_zero_iff.mpr
        intro v _
        cases v with
        | inl a => exact False.elim (Nat.not_lt_zero _ a.2)
        | inr b => exact False.elim (Nat.not_lt_zero _ b.2)
      rw [h0_fin, h0_v]
    · have h1 : cardFin (2 * n + 1) (fun i => U i ∧ i ≠ zVert n) ≤ cardV n (fun v => U (liftV n v)) := by
        change listCard (List.finRange (2 * n + 1)) (fun i => U i ∧ i ≠ zVert n) ≤
          listCard (allV n) (fun v => U (liftV n v))
        let f : Fin (2 * n + 1) → V n := fun i =>
          if h : i.1 < 2 * n then decodeV n ⟨i.1, h⟩ else .inl ⟨0, Nat.pos_of_ne_zero hn0⟩
        apply listCard_le_of_inj (List.nodup_finRange (2 * n + 1)) f
        · intro i _ ⟨hui, hne⟩
          have hlt : i.1 < 2 * n := Classical.byContradiction fun hge =>
            hne (Fin.ext (by dsimp only [zVert]; omega))
          have hfl : liftV n (f i) = i := Fin.ext (by
            dsimp only [f, liftV]; simp only [hlt, dite_true]
            exact congrArg Fin.val (encodeV_decodeV n ⟨i.1, hlt⟩))
          exact ⟨mem_allV _, by rw [hfl]; exact hui⟩
        · intro i _ ⟨_, hnei⟩ j _ ⟨_, hnej⟩ hij
          have hi : i.1 < 2 * n := Classical.byContradiction fun hge =>
            hnei (Fin.ext (by dsimp only [zVert]; omega))
          have hj : j.1 < 2 * n := Classical.byContradiction fun hge =>
            hnej (Fin.ext (by dsimp only [zVert]; omega))
          have hfi : liftV n (f i) = i := Fin.ext (by
            dsimp only [f, liftV]; simp only [hi, dite_true]
            exact congrArg Fin.val (encodeV_decodeV n ⟨i.1, hi⟩))
          have hfj : liftV n (f j) = j := Fin.ext (by
            dsimp only [f, liftV]; simp only [hj, dite_true]
            exact congrArg Fin.val (encodeV_decodeV n ⟨j.1, hj⟩))
          rw [← hfi, ← hfj, hij]
      have h2 : cardV n (fun v => U (liftV n v)) ≤ cardFin (2 * n + 1) (fun i => U i ∧ i ≠ zVert n) := by
        change listCard (allV n) (fun v => U (liftV n v)) ≤
          listCard (List.finRange (2 * n + 1)) (fun i => U i ∧ i ≠ zVert n)
        apply listCard_le_of_inj (nodup_allV n) (liftV n)
        · intro v _ hv; exact ⟨List.mem_finRange _, hv, liftV_ne_zVert n v⟩
        · intro u _ _ v _ _ huv; exact liftV_inj n huv
      omega
  rw [hz, hrest] at hadd
  omega

def subSGraph {n : Nat} (G : BipGraph n) (W : V n → Prop) : SGraph (2 * n) where
  adj i j := W (decodeV n i) ∧ W (decodeV n j) ∧ G.adj (decodeV n i) (decodeV n j)
  symm h := ⟨h.2.1, h.1, G.adj_symm h.2.2⟩
  loopless i h := G.adj_irrefl (decodeV n i) h.2.2

theorem subSGraph_adj_encodeV {n : Nat} (G : BipGraph n) (W : V n → Prop) (u v : V n) :
    (subSGraph G W).adj (encodeV n u) (encodeV n v) ↔ W u ∧ W v ∧ G.adj u v := by
  simp [subSGraph, decodeV_encodeV]

def subSGraphWithZ {n : Nat} (G : BipGraph n) (W : V n → Prop) (x y : V n) : SGraph (2 * n + 1) where
  adj i j :=
    if hi : i.1 < 2 * n then
      if hj : j.1 < 2 * n then
        W (decodeV n ⟨i.1, hi⟩) ∧ W (decodeV n ⟨j.1, hj⟩) ∧
          G.adj (decodeV n ⟨i.1, hi⟩) (decodeV n ⟨j.1, hj⟩)
      else decodeV n ⟨i.1, hi⟩ = x ∨ decodeV n ⟨i.1, hi⟩ = y
    else
      if hj : j.1 < 2 * n then
        decodeV n ⟨j.1, hj⟩ = x ∨ decodeV n ⟨j.1, hj⟩ = y
      else False
  symm := by
    intro i j h
    by_cases hi : i.1 < 2 * n <;> by_cases hj : j.1 < 2 * n
    · simp only [hi, hj, dite_true] at h ⊢
      exact ⟨h.2.1, h.1, G.adj_symm h.2.2⟩
    · simp only [hi, hj, dite_true, dite_false] at h ⊢; exact h
    · simp only [hi, hj, dite_true, dite_false] at h ⊢; exact h
    · simp only [hi, hj, dite_false] at h
  loopless := by
    intro i h
    by_cases hi : i.1 < 2 * n
    · simp only [hi, dite_true] at h; exact G.adj_irrefl _ h.2.2
    · simp only [hi, dite_false] at h

theorem subSGraphWithZ_adj_liftV {n : Nat} (G : BipGraph n) (W : V n → Prop) (x y u v : V n) :
    (subSGraphWithZ G W x y).adj (liftV n u) (liftV n v) ↔ W u ∧ W v ∧ G.adj u v := by
  have hu : (liftV n u).1 < 2 * n := (encodeV n u).2
  have hv : (liftV n v).1 < 2 * n := (encodeV n v).2
  have hdu : decodeV n ⟨(liftV n u).1, hu⟩ = u := by
    have heq : (⟨(liftV n u).1, hu⟩ : Fin (2 * n)) = encodeV n u := Fin.ext rfl
    rw [heq, decodeV_encodeV]
  have hdv : decodeV n ⟨(liftV n v).1, hv⟩ = v := by
    have heq : (⟨(liftV n v).1, hv⟩ : Fin (2 * n)) = encodeV n v := Fin.ext rfl
    rw [heq, decodeV_encodeV]
  dsimp only [subSGraphWithZ]
  simp only [hu, hv, dite_true, hdu, hdv]

theorem subSGraphWithZ_adj_z_liftV {n : Nat} (G : BipGraph n) (W : V n → Prop) (x y v : V n) :
    (subSGraphWithZ G W x y).adj (zVert n) (liftV n v) ↔ v = x ∨ v = y := by
  have hz : ¬ ((zVert n).1 < 2 * n) := by dsimp only [zVert]; omega
  have hv : (liftV n v).1 < 2 * n := (encodeV n v).2
  have hdv : decodeV n ⟨(liftV n v).1, hv⟩ = v := by
    have heq : (⟨(liftV n v).1, hv⟩ : Fin (2 * n)) = encodeV n v := Fin.ext rfl
    rw [heq, decodeV_encodeV]
  dsimp only [subSGraphWithZ]
  simp only [hz, hv, dite_false, dite_true, hdv]

theorem subSGraphWithZ_adj_liftV_z {n : Nat} (G : BipGraph n) (W : V n → Prop) (x y v : V n) :
    (subSGraphWithZ G W x y).adj (liftV n v) (zVert n) ↔ v = x ∨ v = y := by
  constructor
  · intro h; exact (subSGraphWithZ_adj_z_liftV G W x y v).mp ((subSGraphWithZ G W x y).symm h)
  · intro h; exact (subSGraphWithZ G W x y).symm ((subSGraphWithZ_adj_z_liftV G W x y v).mpr h)

theorem reachIn_lift_subSGraph {n : Nat} (G : BipGraph n) (W Q : V n → Prop) {u v : V n}
    (hr : G.ReachIn (fun w => W w ∧ Q w) u v) :
    (subSGraph G W).ReachIn (fun i => Q (decodeV n i)) (encodeV n u) (encodeV n v) := by
  induction hr with
  | refl hx =>
    exact SGraph.ReachIn.refl (by rw [decodeV_encodeV]; exact hx.2)
  | step h1 h2 hadj ih =>
    rename_i y z
    have hyW : W y := (G.reachIn_snd_mem h1).1
    refine SGraph.ReachIn.step ih (by rw [decodeV_encodeV]; exact h2.2) ?_
    exact (subSGraph_adj_encodeV G W y z).mpr ⟨hyW, h2.1, hadj⟩

theorem reachIn_lift_subSGraphWithZ {n : Nat} (G : BipGraph n) (W Q : V n → Prop) (x y : V n)
    {u v : V n} (hr : G.ReachIn (fun w => W w ∧ Q w) u v) :
    (subSGraphWithZ G W x y).ReachIn (fun i => ∃ w, W w ∧ Q w ∧ i = liftV n w) (liftV n u) (liftV n v) := by
  induction hr with
  | refl hx =>
    exact SGraph.ReachIn.refl ⟨u, hx.1, hx.2, rfl⟩
  | step h1 h2 hadj ih =>
    rename_i b c
    have hbW : W b := (G.reachIn_snd_mem h1).1
    refine SGraph.ReachIn.step ih ⟨c, h2.1, h2.2, rfl⟩ ?_
    exact (subSGraphWithZ_adj_liftV G W x y b c).mpr ⟨hbW, h2.1, hadj⟩

/-- Lift a simple cycle in `subSGraph G W` to `G.SimpleCycle` with all vertices in `W`. -/
theorem simpleCycle_of_subSGraph {n : Nat} (G : BipGraph n) (W : V n → Prop)
    (C : (subSGraph G W).SimpleCycle) :
    ∃ C_G : G.SimpleCycle, (∀ v ∈ C_G.verts, W v) ∧ ∀ v : V n, v ∈ C_G.verts ↔ encodeV n v ∈ C.verts := by
  let H := subSGraph G W
  change H.SimpleCycle at C
  let l := C.verts.map (decodeV n)
  have hlen : 3 ≤ l.length := by simp [l, C.len_ge]
  have hnd : l.Nodup := by
    have haux : ∀ l' : List (Fin (2 * n)), l'.Nodup → (l'.map (decodeV n)).Nodup := by
      intro l' hl'
      induction l' with
      | nil => simp
      | cons i is ih =>
        rw [List.nodup_cons] at hl'
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hl'.2⟩
        intro hmem
        rw [List.mem_map] at hmem
        rcases hmem with ⟨j, hj, hij⟩
        exact hl'.1 ((decodeV_inj n hij.symm) ▸ hj)
    exact haux C.verts C.nodup
  have hmem_W : ∀ v ∈ l, W v := by
    intro v hv
    rw [List.mem_map] at hv
    rcases hv with ⟨i, hi, rfl⟩
    rcases List.mem_iff_getElem.mp hi with ⟨k, hk, rfl⟩
    have he := C.edges ⟨k, hk⟩
    exact he.1
  have hadj_map : ∀ i j : Nat, (hi : i < C.verts.length) → (hj : j < C.verts.length) →
      H.adj (C.verts[i]'hi) (C.verts[j]'hj) → G.adj (l[i]'(by simpa [l] using hi)) (l[j]'(by simpa [l] using hj)) := by
    intro i j hi hj he
    simp only [l, List.getElem_map]
    exact he.2.2
  have hchain : G.AdjChain l := by
    have haux : ∀ l' : List (Fin (2 * n)), H.AdjChain l' → G.AdjChain (l'.map (decodeV n)) := by
      intro l' hl'
      induction l' with
      | nil => trivial
      | cons a as ih =>
        cases as with
        | nil => trivial
        | cons b bs =>
          exact ⟨hl'.1.2.2, ih hl'.2⟩
    exact haux C.verts C.adjChain
  have hwrap : G.adj (l[l.length - 1]'(by omega)) (l[0]'(by omega)) := by
    have hL := C.len_ge
    have he := C.edges ⟨C.verts.length - 1, by omega⟩
    have hmod : ((C.verts.length - 1) + 1) % C.verts.length = 0 := by
      rw [show C.verts.length - 1 + 1 = C.verts.length by omega, Nat.mod_self]
    simp only [hmod] at he
    have h1 : l[l.length - 1]'(by omega) = decodeV n (C.verts[C.verts.length - 1]'(by omega)) := by
      simp [l]
    have h2 : l[0]'(by omega) = decodeV n (C.verts[0]'(by omega)) := by simp [l]
    rw [h1, h2]
    exact he.2.2
  refine ⟨G.simpleCycleOfChain l hlen hnd hchain hwrap, hmem_W, ?_⟩
  intro v
  change v ∈ l ↔ encodeV n v ∈ C.verts
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩; rw [encodeV_decodeV]; exact hi
  · intro hv; exact ⟨encodeV n v, hv, decodeV_encodeV n v⟩

/-- Every simple cycle of `subSGraphWithZ G W x y` (`x ≠ y`) containing `z` also contains `x` and `y`. -/
theorem subSGraphWithZ_cycle_contains_xy {n : Nat} (G : BipGraph n) (W : V n → Prop)
    {x y : V n} (hxy : x ≠ y) (C : (subSGraphWithZ G W x y).SimpleCycle)
    (hz : zVert n ∈ C.verts) :
    liftV n x ∈ C.verts ∧ liftV n y ∈ C.verts := by
  let L := C.verts.length
  have hL : 3 ≤ L := C.len_ge
  rcases List.mem_iff_getElem.mp hz with ⟨k, hk, hzk⟩
  let p := if k = 0 then L - 1 else k - 1
  let q := (k + 1) % L
  have hp_lt : p < L := by dsimp only [p]; split <;> omega
  have hq_lt : q < L := Nat.mod_lt _ (by omega)
  have hpk : p ≠ k := by dsimp only [p]; split <;> omega
  have hqk : q ≠ k := by
    dsimp only [q]
    by_cases hk1 : k + 1 < L
    · rw [Nat.mod_eq_of_lt hk1]; omega
    · rw [show k + 1 = L by omega, Nat.mod_self]; omega
  have hpq : p ≠ q := by
    dsimp only [p, q]
    by_cases hk0 : k = 0 <;> by_cases hk1 : k + 1 < L
    · simp only [hk0, ite_true]
      rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < L)]
      omega
    · simp only [hk0, ite_true]; omega
    · simp only [hk0, ite_false]; rw [Nat.mod_eq_of_lt hk1]; omega
    · simp only [hk0, ite_false]; rw [show k + 1 = L by omega, Nat.mod_self]; omega
  have hp_mod : (p + 1) % L = k := by
    dsimp only [p]
    by_cases hk0 : k = 0
    · simp only [hk0, ite_true]; rw [show L - 1 + 1 = L by omega, Nat.mod_self]
    · simp only [hk0, ite_false]; rw [show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt hk]
  have he1 : (subSGraphWithZ G W x y).adj (C.verts[p]'hp_lt) (zVert n) := by
    have he := C.edges ⟨p, hp_lt⟩
    dsimp only [L] at hp_mod
    have hget : C.verts[(p + 1) % C.verts.length]'(Nat.mod_lt _ (by omega)) = zVert n := by
      simp only [hp_mod, hzk]
    change (subSGraphWithZ G W x y).adj (C.verts[p]'hp_lt)
      (C.verts[(p + 1) % C.verts.length]'(Nat.mod_lt _ (by omega))) at he
    rw [hget] at he
    exact he
  have he2 : (subSGraphWithZ G W x y).adj (zVert n) (C.verts[q]'hq_lt) := by
    have he := C.edges ⟨k, hk⟩
    simpa [hzk, q] using he
  have hp_ne_z : C.verts[p]'hp_lt ≠ zVert n := fun heq =>
    hpk (nodup_getElem_inj' C.nodup hp_lt hk (heq.trans hzk.symm))
  have hq_ne_z : C.verts[q]'hq_lt ≠ zVert n := fun heq =>
    hqk (nodup_getElem_inj' C.nodup hq_lt hk (heq.trans hzk.symm))
  have hp_ne_q : C.verts[p]'hp_lt ≠ C.verts[q]'hq_lt := fun heq =>
    hpq (nodup_getElem_inj' C.nodup hp_lt hq_lt heq)
  rcases zVert_eq_or_liftV n (C.verts[p]'hp_lt) with hpz | ⟨vp, hvp⟩
  · exact False.elim (hp_ne_z hpz)
  rcases zVert_eq_or_liftV n (C.verts[q]'hq_lt) with hqz | ⟨vq, hvq⟩
  · exact False.elim (hq_ne_z hqz)
  rw [hvp] at he1
  rw [hvq] at he2
  have hvp_xy : vp = x ∨ vp = y := (subSGraphWithZ_adj_liftV_z G W x y vp).mp he1
  have hvq_xy : vq = x ∨ vq = y := (subSGraphWithZ_adj_z_liftV G W x y vq).mp he2
  have hvp_ne_vq : vp ≠ vq := fun heq => hp_ne_q (hvp.trans (congrArg (liftV n) heq |>.trans hvq.symm))
  have hmem_p : liftV n vp ∈ C.verts := hvp ▸ List.getElem_mem hp_lt
  have hmem_q : liftV n vq ∈ C.verts := hvq ▸ List.getElem_mem hq_lt
  rcases hvp_xy with rfl | rfl <;> rcases hvq_xy with rfl | rfl
  · exact False.elim (hvp_ne_vq rfl)
  · exact ⟨hmem_p, hmem_q⟩
  · exact ⟨hmem_q, hmem_p⟩
  · exact False.elim (hvp_ne_vq rfl)

/-- Helper: `bipFirstOpt` and `GorskyKuske.firstOpt` agree identically, and likewise `lastOpt`. -/
theorem bip_firstOpt_eq {α : Type _} (l : List α) : BipGraph.firstOpt l = firstOpt l := by
  cases l <;> rfl

theorem bip_lastOpt_eq {α : Type _} : ∀ l : List α, BipGraph.lastOpt l = lastOpt l
  | [] => rfl
  | [_] => rfl
  | _ :: y :: ys => bip_lastOpt_eq (y :: ys)

/-- Extract a simple `x`–`y` path in `G[W]` of length ≥ 3 from a cycle in `subSGraphWithZ G W x y`
containing `z` and some vertex `w0 ∈ W \ {x, y}`. -/
theorem path_of_subSGraphWithZ_cycle {n : Nat} (G : BipGraph n) (W : V n → Prop)
    {x y : V n} (hxy : x ≠ y) (C : (subSGraphWithZ G W x y).SimpleCycle)
    (hz : zVert n ∈ C.verts)
    (hw0 : ∃ w0, W w0 ∧ w0 ≠ x ∧ w0 ≠ y ∧ liftV n w0 ∈ C.verts) :
    ∃ p : List (V n), G.IsSimplePathIn W p x y ∧ 3 ≤ p.length ∧
      ∀ v : V n, v ∈ p ↔ liftV n v ∈ C.verts := by
  let Hz := subSGraphWithZ G W x y
  change Hz.SimpleCycle at C
  let L := C.verts.length
  have hL3 : 3 ≤ L := C.len_ge
  rcases hw0 with ⟨w0, _, hw0x, hw0y, hw0C⟩
  have hxyC := subSGraphWithZ_cycle_contains_xy G W hxy C hz
  have h4_le_L : 4 ≤ L := by
    have h4 : listCard C.verts (fun i => i = zVert n ∨ i = liftV n x ∨ i = liftV n y ∨ i = liftV n w0) = 4 := by
      have hn1 := (liftV_ne_zVert n x).symm
      have hn2 := (liftV_ne_zVert n y).symm
      have hn3 := (liftV_ne_zVert n w0).symm
      have hxy' : liftV n x ≠ liftV n y := fun h => hxy (liftV_inj n h)
      have hx0 : liftV n x ≠ liftV n w0 := fun h => hw0x (liftV_inj n h).symm
      have hy0 : liftV n y ≠ liftV n w0 := fun h => hw0y (liftV_inj n h).symm
      have hd1 := listCard_union_disjoint (l := C.verts) (P := fun i => i = zVert n)
        (Q := fun i => i = liftV n x ∨ i = liftV n y ∨ i = liftV n w0)
        (by
          rintro i _ ⟨rfl, h | h | h⟩
          · exact hn1 h
          · exact hn2 h
          · exact hn3 h)
      have hd2 := listCard_union_disjoint (l := C.verts) (P := fun i => i = liftV n x)
        (Q := fun i => i = liftV n y ∨ i = liftV n w0)
        (by
          rintro i _ ⟨rfl, h | h⟩
          · exact hxy' h
          · exact hx0 h)
      have hd3 := listCard_union_disjoint (l := C.verts) (P := fun i => i = liftV n y)
        (Q := fun i => i = liftV n w0) (by rintro i _ ⟨rfl, h⟩; exact hy0 h)
      have hs0 := listCard_eq_singleton C.nodup (zVert n) hz
      have hs1 := listCard_eq_singleton C.nodup (liftV n x) hxyC.1
      have hs2 := listCard_eq_singleton C.nodup (liftV n y) hxyC.2
      have hs3 := listCard_eq_singleton C.nodup (liftV n w0) hw0C
      omega
    have hm := listCard_mono (l := C.verts) (Q := fun _ => True)
      (P := fun i => i = zVert n ∨ i = liftV n x ∨ i = liftV n y ∨ i = liftV n w0) (fun _ _ _ => trivial)
    rw [listCard_true] at hm
    omega
  rcases List.mem_iff_getElem.mp hz with ⟨k, hk, hzk⟩
  let rot := C.verts.drop (k + 1) ++ C.verts.take k
  have hrot_len : rot.length = L - 1 := by
    dsimp only [rot]; rw [List.length_append, List.length_drop, List.length_take]
    omega
  have hrot_len3 : 3 ≤ rot.length := by omega
  have hrot_nd : rot.Nodup := by
    dsimp only [rot]
    have hsplit : C.verts.take k ++ C.verts.drop k = C.verts := List.take_append_drop k C.verts
    have hnd_sp : (C.verts.take k ++ C.verts.drop k).Nodup := by rw [hsplit]; exact C.nodup
    have hdisj := (List.nodup_append.mp hnd_sp).2.2
    refine List.nodup_append.mpr ⟨C.nodup.drop, C.nodup.take, fun a ha b hb hab => ?_⟩
    subst hab
    exact hdisj a hb a ((List.drop_eq_getElem_cons hk).symm ▸ List.mem_cons_of_mem _ ha) rfl
  have hrot_ne_z : ∀ i ∈ rot, i ≠ zVert n := by
    intro i hi heq
    subst heq
    dsimp only [rot] at hi
    rcases List.mem_append.mp hi with hiD | hiT
    · rcases List.mem_iff_getElem.mp hiD with ⟨m, hm, hm_eq⟩
      rw [List.getElem_drop] at hm_eq
      have hm_lt : k + 1 + m < L := by rw [List.length_drop] at hm; omega
      have hidx := nodup_getElem_inj' C.nodup hm_lt hk (hm_eq.trans hzk.symm)
      omega
    · rcases List.mem_iff_getElem.mp hiT with ⟨m, hm, hm_eq⟩
      rw [List.getElem_take] at hm_eq
      have hm_lt : m < k := by rw [List.length_take] at hm; omega
      have hidx := nodup_getElem_inj' C.nodup (by omega : m < L) hk (hm_eq.trans hzk.symm)
      omega
  have hrot_mem_C : ∀ i, i ∈ rot ↔ i ∈ C.verts ∧ i ≠ zVert n := by
    intro i
    constructor
    · intro hi
      refine ⟨?_, hrot_ne_z i hi⟩
      dsimp only [rot] at hi
      rcases List.mem_append.mp hi with h | h
      · exact List.mem_of_mem_drop h
      · exact List.mem_of_mem_take h
    · rintro ⟨hiC, hnz⟩
      rcases List.mem_iff_getElem.mp hiC with ⟨m, hm, hm_eq⟩
      have hmk : m ≠ k := fun heq => hnz (hm_eq.symm.trans (heq ▸ hzk))
      dsimp only [rot]
      rw [List.mem_append]
      by_cases hlt : k < m
      · refine Or.inl (List.mem_iff_getElem.mpr ⟨m - (k + 1), by rw [List.length_drop]; omega, ?_⟩)
        rw [List.getElem_drop]; rw [← hm_eq]; congr 1; omega
      · refine Or.inr (List.mem_iff_getElem.mpr ⟨m, by rw [List.length_take]; omega, ?_⟩)
        rw [List.getElem_take]; exact hm_eq
  have hrot_ch : Hz.AdjChain rot := by
    have hCc := C.adjChain
    dsimp only [rot]
    by_cases h1 : k + 1 < L
    · by_cases h0 : k = 0
      · subst h0; simp only [List.take_zero, List.append_nil]; exact Hz.adjChain_drop 1 C.verts hCc
      · have hd_ne : C.verts.drop (k + 1) ≠ [] := by
          intro h; have hl := congrArg List.length h
          simp only [List.length_drop, List.length_nil] at hl; dsimp only [L] at h1; omega
        have ht_ne : C.verts.take k ≠ [] := by
          intro h; have hl := congrArg List.length h
          simp only [List.length_take, List.length_nil, Nat.min_eq_left (Nat.le_of_lt hk)] at hl; omega
        apply Hz.adjChain_append_link _ _ hd_ne ht_ne (Hz.adjChain_drop (k + 1) C.verts hCc) (Hz.adjChain_take k C.verts hCc)
        intro u v hu hv
        have hu' : u = C.verts[L - 1]'(by omega) := by
          have hlg := lastOpt_getLast (C.verts.drop (k + 1)) hd_ne
          have heq := Option.some.inj (hu.symm.trans hlg)
          have hget : (C.verts.drop (k + 1))[(C.verts.drop (k + 1)).length - 1]'(by
              cases h : C.verts.drop (k + 1) with | nil => exact False.elim (hd_ne h) | cons _ _ => simp) =
              C.verts[L - 1]'(by omega) := by
            rw [List.getElem_drop]; congr 1; rw [List.length_drop]; omega
          exact heq.trans hget
        have hv' : v = C.verts[0]'(by omega) := by
          have hfg := firstOpt_get0 (C.verts.take k) ht_ne
          have heq := Option.some.inj (hv.symm.trans hfg)
          rw [List.getElem_take] at heq; exact heq
        rw [hu', hv']
        have he := C.edges ⟨L - 1, by omega⟩
        have hmod : ((L - 1) + 1) % L = 0 := by rw [show L - 1 + 1 = L by omega, Nat.mod_self]
        simpa [L, hmod] using he
    · have hk_top : k + 1 = L := by omega
      have hdn : C.verts.drop (k + 1) = [] := List.drop_eq_nil_of_le (by omega)
      rw [hdn, List.nil_append]
      exact Hz.adjChain_take k C.verts hCc
  let unlift : Fin (2 * n + 1) → V n := fun i =>
    if h : i.1 < 2 * n then decodeV n ⟨i.1, h⟩ else x
  have hunlift_lift : ∀ v, unlift (liftV n v) = v := fun v => by
    dsimp only [unlift]
    have hv : (liftV n v).1 < 2 * n := (encodeV n v).2
    simp only [hv, dite_true]
    have heq : (⟨(liftV n v).1, hv⟩ : Fin (2 * n)) = encodeV n v := Fin.ext rfl
    rw [heq, decodeV_encodeV]
  have hunlift_inj : ∀ i j, i ≠ zVert n → j ≠ zVert n → unlift i = unlift j → i = j := by
    intro i j hi hj heq
    rcases zVert_eq_or_liftV n i with rfl | ⟨u, rfl⟩; exact False.elim (hi rfl)
    rcases zVert_eq_or_liftV n j with rfl | ⟨v, rfl⟩; exact False.elim (hj rfl)
    rw [hunlift_lift, hunlift_lift] at heq
    rw [heq]
  let p0 := rot.map unlift
  have hp0_len : 3 ≤ p0.length := by simpa [p0] using hrot_len3
  have hp0_ne : p0 ≠ [] := by intro h; rw [h] at hp0_len; simp at hp0_len
  have hp0_nd : p0.Nodup := by
    dsimp only [p0]
    have : ∀ l : List (Fin (2 * n + 1)), l.Nodup → (∀ i ∈ l, i ≠ zVert n) → (l.map unlift).Nodup := by
      intro l hl hnz
      induction l with
      | nil => simp
      | cons a as ih =>
        rw [List.nodup_cons] at hl
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hl.2 (fun i hi => hnz i (List.mem_cons_of_mem a hi))⟩
        intro hm
        rw [List.mem_map] at hm
        rcases hm with ⟨j, hj, hju⟩
        exact hl.1 (hunlift_inj j a (hnz j (List.mem_cons_of_mem a hj)) (hnz a List.mem_cons_self) hju ▸ hj)
    exact this rot hrot_nd hrot_ne_z
  have hp0_adj_W : G.AdjChain p0 ∧ ∀ z ∈ p0, W z := by
    have haux : ∀ l : List (Fin (2 * n + 1)), 2 ≤ l.length → (∀ i ∈ l, i ≠ zVert n) →
        Hz.AdjChain l → G.AdjChain (l.map unlift) ∧ ∀ z ∈ l.map unlift, W z := by
      intro l hl2 hnz hch
      induction l with
      | nil => simp at hl2
      | cons a as ih =>
        cases as with
        | nil => simp at hl2
        | cons b bs =>
          have ha_lt : a.1 < 2 * n := Classical.byContradiction fun h =>
            hnz a List.mem_cons_self (Fin.ext (by dsimp only [zVert]; omega))
          have hb_lt : b.1 < 2 * n := Classical.byContradiction fun h =>
            hnz b (List.mem_cons_of_mem a List.mem_cons_self) (Fin.ext (by dsimp only [zVert]; omega))
          have hadj_ab := hch.1
          dsimp only [Hz, subSGraphWithZ] at hadj_ab
          simp only [ha_lt, hb_lt, dite_true] at hadj_ab
          have hua : unlift a = decodeV n ⟨a.1, ha_lt⟩ := by dsimp only [unlift]; simp [ha_lt]
          have hub : unlift b = decodeV n ⟨b.1, hb_lt⟩ := by dsimp only [unlift]; simp [hb_lt]
          cases bs with
          | nil =>
            simp only [List.map_cons, List.map_nil]
            refine ⟨⟨by rw [hua, hub]; exact hadj_ab.2.2, trivial⟩, fun z hz => ?_⟩
            rw [List.mem_cons] at hz
            rcases hz with rfl | h1
            · rw [hua]; exact hadj_ab.1
            · rw [List.mem_singleton] at h1; rw [h1, hub]; exact hadj_ab.2.1
          | cons c cs =>
            have ih' := ih (by simp) (fun i hi => hnz i (List.mem_cons_of_mem a hi)) hch.2
            simp only [List.map_cons]
            refine ⟨⟨by rw [hua, hub]; exact hadj_ab.2.2, ih'.1⟩, fun z hz => ?_⟩
            rw [List.mem_cons] at hz
            rcases hz with rfl | hz'
            · rw [hua]; exact hadj_ab.1
            · exact ih'.2 z hz'
    exact haux rot (by omega) hrot_ne_z hrot_ch
  have hrot_ne : rot ≠ [] := by intro h; rw [h] at hrot_len3; simp at hrot_len3
  let r0 := rot[0]'(by omega)
  let rL := rot[rot.length - 1]'(by omega)
  have hr0_C : r0 ∈ C.verts := (hrot_mem_C r0).mp (List.getElem_mem _) |>.1
  have hrL_C : rL ∈ C.verts := (hrot_mem_C rL).mp (List.getElem_mem _) |>.1
  have hr0_eq : r0 = C.verts[(k + 1) % L]'(Nat.mod_lt _ (by omega)) := by
    dsimp only [r0, rot]
    by_cases h1 : k + 1 < L
    · have hlen_d : 0 < (C.verts.drop (k + 1)).length := by rw [List.length_drop]; omega
      rw [List.getElem_append_left hlen_d, List.getElem_drop]
      have hmod1 : (k + 1) % L = k + 1 := Nat.mod_eq_of_lt h1
      simp only [hmod1]
    · have hk_top : k + 1 = L := by omega
      simp only [hk_top, Nat.mod_self]
      have hlen0 : (C.verts.drop L).length = 0 := by rw [List.length_drop]; dsimp only [L]; omega
      rw [List.getElem_append_right (hlen0 ▸ Nat.le_refl 0)]
      simp only [hlen0, Nat.sub_zero, List.getElem_take]
  have hrL_eq : rL = C.verts[if k = 0 then L - 1 else k - 1]'(by split <;> omega) := by
    dsimp only [rL, rot]
    by_cases h0 : k = 0
    · subst h0
      simp only [List.take_zero, List.append_nil, ite_true]
      rw [List.getElem_drop]; congr 1; rw [List.length_drop]; omega
    · have hle : (C.verts.drop (k + 1)).length ≤ (C.verts.drop (k + 1) ++ C.verts.take k).length - 1 := by
        rw [List.length_append, List.length_drop, List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)]; omega
      rw [List.getElem_append_right hle, List.getElem_take]
      simp only [h0, ite_false]; congr 1
      rw [List.length_append, List.length_drop, List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)]; omega
  have hr0_adj : Hz.adj (zVert n) r0 := by
    rw [hr0_eq, ← hzk]; exact C.edges ⟨k, hk⟩
  have hrL_adj : Hz.adj rL (zVert n) := by
    let p_idx := if k = 0 then L - 1 else k - 1
    have hp_lt : p_idx < L := by dsimp only [p_idx]; split <;> omega
    have hp_mod : (p_idx + 1) % L = k := by
      dsimp only [p_idx]
      by_cases h0 : k = 0
      · simp only [h0, ite_true]; rw [show L - 1 + 1 = L by omega, Nat.mod_self]
      · simp only [h0, ite_false]; rw [show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt hk]
    dsimp only [L] at hp_mod
    have hget : C.verts[(p_idx + 1) % C.verts.length]'(Nat.mod_lt _ (by omega)) = zVert n := by
      simp only [hp_mod, hzk]
    have he : Hz.adj (C.verts[p_idx]'hp_lt) (zVert n) := by
      have he0 := C.edges ⟨p_idx, hp_lt⟩
      change Hz.adj (C.verts[p_idx]'hp_lt)
        (C.verts[(p_idx + 1) % C.verts.length]'(Nat.mod_lt _ (by omega))) at he0
      rw [hget] at he0
      exact he0
    have hrL' : C.verts[p_idx]'hp_lt = rL := by
      dsimp only [p_idx]; exact hrL_eq.symm
    rw [hrL'] at he
    exact he
  rcases zVert_eq_or_liftV n r0 with hrz | ⟨u0, hu0⟩
  · exact False.elim (hrot_ne_z r0 (List.getElem_mem _) hrz)
  rcases zVert_eq_or_liftV n rL with hrz | ⟨uL, huL⟩
  · exact False.elim (hrot_ne_z rL (List.getElem_mem _) hrz)
  have hu0_xy : u0 = x ∨ u0 = y := (subSGraphWithZ_adj_z_liftV G W x y u0).mp (hu0 ▸ hr0_adj)
  have huL_xy : uL = x ∨ uL = y := (subSGraphWithZ_adj_liftV_z G W x y uL).mp (huL ▸ hrL_adj)
  have hr0_ne_rL : r0 ≠ rL := fun heq => by
    have := nodup_getElem_inj' hrot_nd (by omega) (by omega) heq
    omega
  have hu0_ne_uL : u0 ≠ uL := fun heq => hr0_ne_rL (hu0.trans (congrArg (liftV n) heq |>.trans huL.symm))
  have hfst0 : firstOpt p0 = some u0 := by
    have h1 := firstOpt_get0 p0 hp0_ne
    have hget : p0[0]'(by omega) = unlift r0 := by
      dsimp only [p0, r0]; simp
    rw [h1, hget, hu0, hunlift_lift]
  have hlst0 : lastOpt p0 = some uL := by
    have hlg := lastOpt_getLast p0 hp0_ne
    have hget : p0[p0.length - 1]'(by omega) = unlift rL := by
      dsimp only [p0, rL]; simp
    rw [hlg, hget, huL, hunlift_lift]
  have hp0_mem : ∀ v, v ∈ p0 ↔ liftV n v ∈ C.verts := by
    intro v
    constructor
    · intro hv
      rw [List.mem_map] at hv
      rcases hv with ⟨i, hi, hiv⟩
      have hnz := hrot_ne_z i hi
      have hli := hunlift_inj (liftV n v) i (liftV_ne_zVert n v) hnz ((hunlift_lift v).trans hiv.symm)
      rw [hli]
      exact (hrot_mem_C i).mp hi |>.1
    · intro hv
      have hrot_v := (hrot_mem_C (liftV n v)).mpr ⟨hv, liftV_ne_zVert n v⟩
      rw [← hunlift_lift v]
      exact List.mem_map_of_mem hrot_v
  rcases hu0_xy with hu0_x | hu0_y <;> rcases huL_xy with huL_x | huL_y
  · exact False.elim (hu0_ne_uL (hu0_x.trans huL_x.symm))
  · exact ⟨p0, ⟨hp0_ne, hp0_nd, hu0_x ▸ (bip_firstOpt_eq p0).trans hfst0,
        huL_y ▸ (bip_lastOpt_eq p0).trans hlst0, hp0_adj_W.2, hp0_adj_W.1⟩, hp0_len, hp0_mem⟩
  · have hrev_fst : BipGraph.firstOpt p0.reverse = some x := by
      rw [bip_firstOpt_eq, firstOpt_reverse, hlst0, huL_x]
    have hrev_lst : BipGraph.lastOpt p0.reverse = some y := by
      rw [bip_lastOpt_eq, lastOpt_reverse, hfst0, hu0_y]
    have hrev_ch : G.AdjChain p0.reverse := by
      have haux : ∀ l : List (V n), G.AdjChain l → G.AdjChain l.reverse := by
        intro l hc
        induction l with
        | nil => trivial
        | cons a as ih =>
          cases as with
          | nil => trivial
          | cons b bs =>
            rw [List.reverse_cons]
            apply G.adjChain_snoc _ b a
            · rw [bip_lastOpt_eq, lastOpt_reverse]; rfl
            · exact ih hc.2
            · exact G.adj_symm hc.1
      exact haux p0 hp0_adj_W.1
    refine ⟨p0.reverse, ⟨by simp [hp0_ne], nodup_reverse' hp0_nd, hrev_fst, hrev_lst,
        fun v hv => hp0_adj_W.2 v (List.mem_reverse.mp hv), hrev_ch⟩, by simpa using hp0_len, ?_⟩
    intro v; rw [List.mem_reverse]; exact hp0_mem v
  · exact False.elim (hu0_ne_uL (hu0_y.trans huL_y.symm))

/-- Connect two vertices `x ≠ y ∉ K` through a connected component/region `K` when each has
a neighbor in `K`, producing a simple `x`–`y` path of length ≥ 3 inside `K ∪ {x, y}`. -/
theorem single_ear_path {n : Nat} (G : BipGraph n) (K : V n → Prop)
    (hconn : G.ConnectedIn K) {x y : V n} (hxy : x ≠ y) (hnKx : ¬ K x) (hnKy : ¬ K y)
    {ux uy : V n} (hux : K ux) (huy : K uy) (hadjx : G.adj x ux) (hadjy : G.adj uy y) :
    ∃ p : List (V n), G.IsSimplePathIn (fun v => K v ∨ v = x ∨ v = y) p x y ∧
      3 ≤ p.length ∧ (∀ v ∈ p, K v ∨ v = x ∨ v = y) := by
  rcases G.exists_simple_path_of_reachIn (hconn.2 ux uy hux huy) with ⟨q, hq_ne, hq_nd, hq_fst, hq_lst, hq_K, hq_ch⟩
  let p := x :: q ++ [y]
  have hnx : x ∉ q := fun hx => hnKx (hq_K x hx)
  have hny : y ∉ q := fun hy => hnKy (hq_K y hy)
  have hp_nd : p.Nodup := by
    change (x :: (q ++ [y])).Nodup
    rw [List.nodup_cons, List.nodup_append]
    refine ⟨fun hx => by
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hnx hx
      · exact hxy rfl, hq_nd, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
    intro a ha b hb hab
    simp only [List.mem_singleton] at hb; subst hb; subst hab
    exact hny ha
  have hp_ch : G.AdjChain p := by
    have hq_snoc : G.AdjChain (q ++ [y]) := by
      apply G.adjChain_snoc q uy y hq_lst hq_ch hadjy
    change G.AdjChain (x :: (q ++ [y]))
    cases hq : q with
    | nil => exact False.elim (hq_ne hq)
    | cons u0 us =>
      have hu0 : u0 = ux := by
        rw [hq] at hq_fst; exact Option.some.inj hq_fst
      subst u0
      rw [hq] at hq_snoc
      exact ⟨hadjx, hq_snoc⟩
  have hp_fst : BipGraph.firstOpt p = some x := rfl
  have hp_lst : BipGraph.lastOpt p = some y := by
    change BipGraph.lastOpt ((x :: q) ++ [y]) = some y
    rw [bip_lastOpt_eq]
    exact lastOpt_snoc (x :: q) y
  have hp_mem : ∀ v ∈ p, K v ∨ v = x ∨ v = y := by
    intro v hv
    change v ∈ x :: (q ++ [y]) at hv
    rw [List.mem_cons, List.mem_append, List.mem_singleton] at hv
    rcases hv with rfl | hq | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (hq_K v hq)
    · exact Or.inr (Or.inr rfl)
  have hq_len : 1 ≤ q.length := by
    cases hq : q with | nil => exact False.elim (hq_ne hq) | cons _ _ => simp
  have hp_len : 3 ≤ p.length := by
    change (x :: (q ++ [y])).length ≥ 3
    simp; omega
  exact ⟨p, ⟨by simp [p], hp_nd, hp_fst, hp_lst, hp_mem, hp_ch⟩, hp_len, hp_mem⟩

end Embeddings

namespace BipGraph

section PathExtensionSection
variable {n : Nat}

private theorem connectedIn_of_touch (G : BipGraph n) {D S T : V n → Prop}
    (hD_ne : ∃ u0, D u0) (hST : ∀ s, S s → T s)
    (hD_touch : ∀ t, T t → ∀ u, D u → ∃ v, D v ∧ G.ReachIn D u v ∧ G.adj t v)
    (Q : V n → Prop) (hQS : ∀ q, Q q → S q) (hQ_ne : ∃ t0, Q t0) :
    G.ConnectedIn (fun v => D v ∨ Q v) := by
  rcases hQ_ne with ⟨t0, ht0Q⟩
  have ht0T : T t0 := hST t0 (hQS t0 ht0Q)
  have hreach_t0 : ∀ v, D v ∨ Q v → G.ReachIn (fun z => D z ∨ Q z) v t0 := by
    intro v hv
    rcases hv with hvD | hvQ
    · rcases hD_touch t0 ht0T v hvD with ⟨w, hwD, hvw, hadj⟩
      have hvw' : G.ReachIn (fun z => D z ∨ Q z) v w := G.reachIn_mono (fun _ h => Or.inl h) hvw
      exact ReachIn.step hvw' (Or.inr ht0Q) (G.adj_symm hadj)
    · rcases hD_ne with ⟨u0, hu0D⟩
      rcases hD_touch v (hST v (hQS v hvQ)) u0 hu0D with ⟨w1, hw1D, hu0w1, hadj1⟩
      rcases hD_touch t0 ht0T u0 hu0D with ⟨w2, hw2D, hu0w2, hadj2⟩
      have hv_w1 : G.ReachIn (fun z => D z ∨ Q z) v w1 :=
        ReachIn.step (ReachIn.refl (Or.inr hvQ)) (Or.inl hw1D) hadj1
      have hw1_u0 : G.ReachIn (fun z => D z ∨ Q z) w1 u0 :=
        G.reachIn_mono (fun _ h => Or.inl h) (G.reachIn_symm hu0w1)
      have hu0_w2 : G.ReachIn (fun z => D z ∨ Q z) u0 w2 :=
        G.reachIn_mono (fun _ h => Or.inl h) hu0w2
      have hw2_t0 : G.ReachIn (fun z => D z ∨ Q z) w2 t0 :=
        ReachIn.step (ReachIn.refl (Or.inl hw2D)) (Or.inr ht0Q) (G.adj_symm hadj2)
      exact G.reachIn_trans hv_w1 (G.reachIn_trans hw1_u0 (G.reachIn_trans hu0_w2 hw2_t0))
  refine ⟨⟨t0, Or.inr ht0Q⟩, fun a b ha hb => ?_⟩
  exact G.reachIn_trans (hreach_t0 a ha) (G.reachIn_symm (hreach_t0 b hb))

/-- Unified separator contradiction used in both the base cycle (`s = 0`) and inductive fan
absorption (`s ≥ 1`) inside `universal_k_cut_path_extension`. -/
private theorem universal_sep_contradiction (G : BipGraph n) {k s : Nat}
    (hκ : G.HasConnectivity k) {D D_other T S : V n → Prop}
    (hTcard : cardV n T = k)
    (hDisj_DT : ∀ v, ¬ (D v ∧ T v)) (hDisj_DO : ∀ v, ¬ (D v ∧ D_other v))
    (hDisj_OT : ∀ v, ¬ (D_other v ∧ T v))
    (hPart : ∀ v, D v ∨ D_other v ∨ T v)
    (hNoEdge : ∀ u v, D u → D_other v → ¬ G.adj u v)
    (hDO_ne : ∃ w, D_other w) (hkD : k + 1 ≤ cardV n D)
    (hST : ∀ v, S v → T v)
    {w : V n} (hwS : S w)
    (hw_deg : s + 2 ≤ cardV n (fun u => D u ∧ G.adj w u) + cardV n (fun u => S u ∧ G.adj w u))
    (U' : V n → Prop) (hU'_sub : ∀ v, U' v → D v ∨ S v) (hnU'w : ¬ U' w)
    (hU'_le : cardV n U' ≤ s + 1) :
    let D1' := G.CompOf (fun v => D v ∨ S v) U' w
    let D2' := fun v => (D v ∨ S v) ∧ ¬ U' v ∧ ¬ D1' v
    (hs_d2 : s + 2 ≤ cardV n (fun v => U' v ∧ S v) + cardV n (fun v => S v ∧ D2' v)) →
    False := by
  intro D1' D2' hs_d2
  have hnoEdge_D : ∀ u v, D u → ¬ D v → ¬ T v → ¬ G.adj u v := fun u v hu hnD hnT hadj => by
    rcases hPart v with h | hO | hT
    · exact hnD h
    · exact hNoEdge u v hu hO hadj
    · exact hnT hT
  by_cases hD1_D : ∃ u0, D1' u0 ∧ D u0
  · rcases hD1_D with ⟨u0, hu0_1, hu0_D⟩
    rcases hDO_ne with ⟨v0, hv0_O⟩
    let X : V n → Prop := fun v => (U' v ∧ D v) ∨ (T v ∧ ¬ (S v ∧ D2' v))
    have hdisj_UD : ∀ v, ¬ ((U' v ∧ D v) ∧ (T v ∧ ¬ (S v ∧ D2' v))) := fun v ⟨⟨_, hD⟩, ⟨hT, _⟩⟩ =>
      hDisj_DT v ⟨hD, hT⟩
    have hX_sum : cardV n X = cardV n (fun v => U' v ∧ D v) +
        cardV n (fun v => T v ∧ ¬ (S v ∧ D2' v)) :=
      cardV_union_disjoint hdisj_UD
    have hT_comp := cardV_add_compl T (fun v => S v ∧ D2' v)
    have hTS_eq : cardV n (fun v => T v ∧ S v ∧ D2' v) = cardV n (fun v => S v ∧ D2' v) :=
      cardV_congr (fun v => ⟨fun ⟨_, hS, h2⟩ => ⟨hS, h2⟩, fun ⟨hS, h2⟩ => ⟨hST v hS, hS, h2⟩⟩)
    have hU'_split : cardV n U' = cardV n (fun v => U' v ∧ D v) + cardV n (fun v => U' v ∧ S v) := by
      have hdisj : ∀ v, ¬ ((U' v ∧ D v) ∧ (U' v ∧ S v)) := fun v ⟨⟨_, hD⟩, ⟨_, hS⟩⟩ =>
        hDisj_DT v ⟨hD, hST v hS⟩
      have hu := cardV_union_disjoint hdisj
      have hc : cardV n (fun v => (U' v ∧ D v) ∨ (U' v ∧ S v)) = cardV n U' :=
        cardV_congr (fun v => ⟨fun h => h.elim (fun a => a.1) (fun a => a.1),
          fun hu => (hU'_sub v hu).elim (fun hD => Or.inl ⟨hu, hD⟩) (fun hS => Or.inr ⟨hu, hS⟩)⟩)
      omega
    have hX_lt : cardV n X < k := by omega
    have hstay : ∀ {a b : V n}, G.ReachIn (fun z => True ∧ ¬ X z) a b →
        (D1' a ∧ D a) → (D1' b ∧ D b) := by
      intro a b hr ⟨ha1, haD⟩
      induction hr with
      | refl _ => exact ⟨ha1, haD⟩
      | step h1 hz hadj ih =>
        rename_i a' z
        rcases ih with ⟨ha'1, ha'D⟩
        have hnXz : ¬ X z := hz.2
        have hnz_O : ¬ D_other z := fun hzO => hNoEdge a' z ha'D hzO hadj
        have hzD : D z := by
          rcases hPart z with h | hO | hT
          · exact h
          · exact False.elim (hnz_O hO)
          · have hS2 : S z ∧ D2' z := Classical.byContradiction fun hn => hnXz (Or.inr ⟨hT, hn⟩)
            have hz_nU' : ¬ U' z := hS2.2.2.1
            have hz_1 : D1' z := G.compOf_closed ha'1 (Or.inr hS2.1) hz_nU' hadj
            exact False.elim (hS2.2.2.2 hz_1)
        have hnz_U' : ¬ U' z := fun hzU => hnXz (Or.inl ⟨hzU, hzD⟩)
        exact ⟨G.compOf_closed ha'1 (Or.inl hzD) hnz_U' hadj, hzD⟩
    have hnXu0 : ¬ X u0 := by
      rintro (⟨huU, _⟩ | ⟨huT, _⟩)
      · exact (G.compOf_subset hu0_1).2 huU
      · exact hDisj_DT u0 ⟨hu0_D, huT⟩
    have hnXv0 : ¬ X v0 := by
      rintro (⟨_, hvD⟩ | ⟨hvT, _⟩)
      · exact hDisj_DO v0 ⟨hvD, hv0_O⟩
      · exact hDisj_OT v0 ⟨hv0_O, hvT⟩
    have hXcut : G.IsVertexCut X := by
      refine ⟨u0, v0, trivial, hnXu0, trivial, hnXv0, fun hreach => ?_⟩
      exact hDisj_DO v0 ⟨(hstay hreach ⟨hu0_1, hu0_D⟩).2, hv0_O⟩
    have hkX := hκ.1 X hXcut
    omega
  · have hD_disj_1 : ∀ v, D1' v → ¬ D v := fun v hv1 hvD => hD1_D ⟨v, hv1, hvD⟩
    have hDw_sub : cardV n (fun u => D u ∧ G.adj w u) ≤
        cardV n (fun u => U' u ∧ D u ∧ ∃ x, x = w ∧ G.adj x u) := by
      apply cardV_mono
      rintro u ⟨huD, hadj⟩
      have huU : U' u := Classical.byContradiction fun hnU =>
        hD1_D ⟨u, G.compOf_closed (G.compOf_mem_self (Or.inr hwS) hnU'w) (Or.inl huD) hnU hadj, huD⟩
      exact ⟨huU, huD, w, rfl, hadj⟩
    let Y : V n → Prop := fun z => S z ∧ D1' z ∧ G.adj w z
    have hYT : ∀ z, Y z → T z := fun z ⟨hzS, _⟩ => hST z hzS
    have hexpY : cardV n Y ≤ cardV n (fun u => D u ∧ ∃ y, Y y ∧ G.adj y u) :=
      G.boundary_expansion_ge_of_kappa hκ hDisj_DT hnoEdge_D hTcard hkD hYT hDO_ne hDisj_DO hDisj_OT
    have hNY_sub : cardV n (fun u => D u ∧ ∃ y, Y y ∧ G.adj y u) ≤
        cardV n (fun u => U' u ∧ D u ∧ ¬ (∃ x, x = w ∧ G.adj x u)) := by
      apply cardV_mono
      rintro u ⟨huD, y, ⟨hyS, hy1, hwy⟩, hyu⟩
      have huU : U' u := Classical.byContradiction fun hnU =>
        hD1_D ⟨u, G.compOf_closed hy1 (Or.inl huD) hnU hyu, huD⟩
      have hnadj_wu : ¬ G.adj w u := by
        intro hwu
        cases hw' : w with
        | inl aw =>
          cases hy' : y with
          | inl ay => rw [hw', hy'] at hwy; exact G.adj_inl_inl _ _ hwy
          | inr by_ => cases hu' : u with
            | inl au => rw [hw', hu'] at hwu; exact G.adj_inl_inl _ _ hwu
            | inr bu => rw [hy', hu'] at hyu; exact G.adj_inr_inr _ _ hyu
        | inr bw =>
          cases hy' : y with
          | inr by_ => rw [hw', hy'] at hwy; exact G.adj_inr_inr _ _ hwy
          | inl ay => cases hu' : u with
            | inr bu => rw [hw', hu'] at hwu; exact G.adj_inr_inr _ _ hwu
            | inl au => rw [hy', hu'] at hyu; exact G.adj_inl_inl _ _ hyu
      refine ⟨huU, huD, fun ⟨x, hx, hxu⟩ => hnadj_wu (hx ▸ hxu)⟩
    have hSw_split : cardV n (fun u => S u ∧ G.adj w u) =
        cardV n Y + cardV n (fun u => S u ∧ G.adj w u ∧ ¬ D1' u) := by
      have hs := cardV_add_compl (fun u => S u ∧ G.adj w u) D1'
      have h1 : cardV n (fun u => (S u ∧ G.adj w u) ∧ D1' u) = cardV n Y :=
        cardV_congr (fun u => ⟨fun ⟨⟨hs, ha⟩, h1⟩ => ⟨hs, h1, ha⟩, fun ⟨hs, h1, ha⟩ => ⟨⟨hs, ha⟩, h1⟩⟩)
      have h2 : cardV n (fun u => (S u ∧ G.adj w u) ∧ ¬ D1' u) =
          cardV n (fun u => S u ∧ G.adj w u ∧ ¬ D1' u) :=
        cardV_congr (fun u => by simp [and_assoc])
      omega
    have hSnD_sub : cardV n (fun u => S u ∧ G.adj w u ∧ ¬ D1' u) ≤
        cardV n (fun u => U' u ∧ S u) := by
      apply cardV_mono
      rintro u ⟨huS, hadj, hn1⟩
      have huU : U' u := Classical.byContradiction fun hnU =>
        hn1 (G.compOf_closed (G.compOf_mem_self (Or.inr hwS) hnU'w) (Or.inr huS) hnU hadj)
      exact ⟨huU, huS⟩
    have hUD_add := cardV_add_compl (fun u => U' u ∧ D u) (fun u => ∃ x, x = w ∧ G.adj x u)
    have hU'_split : cardV n U' = cardV n (fun u => U' u ∧ D u) + cardV n (fun u => U' u ∧ S u) := by
      have hdisj : ∀ v, ¬ ((U' v ∧ D v) ∧ (U' v ∧ S v)) := fun v ⟨⟨_, hD⟩, ⟨_, hS⟩⟩ =>
        hDisj_DT v ⟨hD, hST v hS⟩
      have hu := cardV_union_disjoint hdisj
      have hc : cardV n (fun v => (U' v ∧ D v) ∨ (U' v ∧ S v)) = cardV n U' :=
        cardV_congr (fun v => ⟨fun h => h.elim (fun a => a.1) (fun a => a.1),
          fun hu => (hU'_sub v hu).elim (fun hD => Or.inl ⟨hu, hD⟩) (fun hS => Or.inr ⟨hu, hS⟩)⟩)
      omega
    have hUD_congr : cardV n (fun u => (U' u ∧ D u) ∧ ¬ (∃ x, x = w ∧ G.adj x u)) =
        cardV n (fun u => U' u ∧ D u ∧ ¬ (∃ x, x = w ∧ G.adj x u)) :=
      cardV_congr (fun u => by simp [and_assoc])
    have hUD_congr2 : cardV n (fun u => (U' u ∧ D u) ∧ ∃ x, x = w ∧ G.adj x u) =
        cardV n (fun u => U' u ∧ D u ∧ ∃ x, x = w ∧ G.adj x u) :=
      cardV_congr (fun u => by simp [and_assoc])
    omega

/-- **Universal `k`-Cut Path Extension Theorem**:
Given a `k`-cut `T` (`4 ≤ k`), disjoint `D, D_other, T` partitioning `V n` with `D_other ≠ ∅`,
no edges between `D` and `D_other`, `|D| ≥ k + 1`, `hD_touch` (every `t ∈ T` touches every piece of `D`),
a subset `S ⊆ T` (`|S| ≥ 3`) with `x ≠ y ∈ S`, and `d_D(w) + d_S(w) ≥ |S| - 1` for every `w ∈ S \ {x, y}`,
there exists a simple `x`–`y` path in `G[D ∪ S]` of length ≥ 3 visiting every vertex of `S`. -/
theorem universal_k_cut_path_extension (G : BipGraph n) {k : Nat}
    (hκ : G.HasConnectivity k) (hk4 : 4 ≤ k)
    {D D_other T S : V n → Prop}
    (hTcard : cardV n T = k)
    (hDisj_DT : ∀ v, ¬ (D v ∧ T v)) (hDisj_DO : ∀ v, ¬ (D v ∧ D_other v))
    (hDisj_OT : ∀ v, ¬ (D_other v ∧ T v))
    (hPart : ∀ v, D v ∨ D_other v ∨ T v)
    (hNoEdge : ∀ u v, D u → D_other v → ¬ G.adj u v)
    (hDO_ne : ∃ w, D_other w) (hkD : k + 1 ≤ cardV n D)
    (hD_touch : ∀ t, T t → ∀ u, D u → ∃ v, D v ∧ G.ReachIn D u v ∧ G.adj t v)
    (hST : ∀ v, S v → T v)
    {x y : V n} (hxS : S x) (hyS : S y) (hxy : x ≠ y)
    (hS3 : 3 ≤ cardV n S)
    (hdeg : ∀ w, S w → w ≠ x → w ≠ y →
      cardV n S - 1 ≤ cardV n (fun u => D u ∧ G.adj w u) + cardV n (fun u => S u ∧ G.adj w u)) :
    ∃ p : List (V n), G.IsSimplePathIn (fun z => D z ∨ S z) p x y ∧
      3 ≤ p.length ∧ ∀ s, S s → s ∈ p := by
  have hD_ne : ∃ u0, D u0 := cardV_pos_iff.mp (by omega)
  let W : V n → Prop := fun z => D z ∨ S z
  let Hz := subSGraphWithZ G W x y
  have hw1_ex : ∃ w1 : V n, S w1 ∧ w1 ≠ x ∧ w1 ≠ y := by
    exact Classical.byContradiction fun hnone => by
      have hsub : cardV n S ≤ cardV n (fun v => v = x ∨ v = y) := by
        apply cardV_mono
        intro v hv
        exact Classical.byContradiction fun hne => hnone ⟨v, hv, fun h => hne (Or.inl h), fun h => hne (Or.inr h)⟩
      have hu := cardV_union_disjoint (P := fun v => v = x) (Q := fun v => v = y)
        (fun _ ⟨h1, h2⟩ => hxy (h1.symm.trans h2))
      rw [cardV_singleton, cardV_singleton] at hu
      omega
  rcases hw1_ex with ⟨w1, hw1S, hw1x, hw1y⟩
  have hbase_cycle : ∃ C : Hz.SimpleCycle, zVert n ∈ C.verts ∧ liftV n w1 ∈ C.verts := by
    refine Hz.menger_two_paths_of_nonadj (liftV_ne_zVert n w1).symm ?_ ?_ ?_
    · rw [subSGraphWithZ_adj_z_liftV]; rintro (h | h)
      · exact hw1x h
      · exact hw1y h
    · have hc := G.connectedIn_of_touch hD_ne hST hD_touch S (fun _ h => h) ⟨x, hxS⟩
      have hr : Hz.ReachIn (fun _ => True) (liftV n x) (liftV n w1) :=
        Hz.reachIn_mono (fun _ _ => trivial)
          (reachIn_lift_subSGraphWithZ G W (fun _ => True) x y
            (G.reachIn_mono (fun z hz => ⟨hz, trivial⟩) (hc.2 x w1 (Or.inr hxS) (Or.inr hw1S))))
      have hzx : Hz.adj (zVert n) (liftV n x) :=
        (subSGraphWithZ_adj_z_liftV G W x y x).mpr (Or.inl rfl)
      exact Hz.reachIn_trans (SGraph.ReachIn.step (SGraph.ReachIn.refl (U := fun _ => True) trivial) trivial hzx) hr
    · intro i hiz hiw1
      rcases zVert_eq_or_liftV n i with rfl | ⟨v, rfl⟩
      · exact False.elim (hiz rfl)
      by_cases hvW : W v
      · by_cases hvS : S v
        · have hv_ne_w1 : v ≠ w1 := fun h => hiw1 (congrArg (liftV n) h)
          let x' := if v = x then y else x
          have hx'S : S x' := by by_cases h : v = x <;> simp [x', h, hxS, hyS]
          have hx'_ne_v : x' ≠ v := by
            by_cases h : v = x
            · simp [x', h]; exact hxy.symm
            · simp [x', h]; exact Ne.symm h
          let S' : V n → Prop := fun z => S z ∧ z ≠ v
          have hc' := G.connectedIn_of_touch hD_ne hST hD_touch S' (fun _ h => h.1) ⟨w1, hw1S, hv_ne_w1.symm⟩
          have hr' : G.ReachIn (fun z => W z ∧ z ≠ v) x' w1 := by
            apply G.reachIn_mono _ (hc'.2 x' w1 (Or.inr ⟨hx'S, hx'_ne_v⟩) (Or.inr ⟨hw1S, hv_ne_w1.symm⟩))
            intro z hz
            rcases hz with hzD | ⟨hzS, hzv⟩
            · exact ⟨Or.inl hzD, fun h => hDisj_DT z ⟨hzD, h ▸ hST v hvS⟩⟩
            · exact ⟨Or.inr hzS, hzv⟩
          have hlift : Hz.ReachIn (fun j => j ≠ liftV n v) (liftV n x') (liftV n w1) := by
            apply Hz.reachIn_mono _ (reachIn_lift_subSGraphWithZ G W (fun z => z ≠ v) x y hr')
            rintro j ⟨z, _, hzv, rfl⟩ heq
            exact hzv (liftV_inj n heq)
          have hzx' : Hz.adj (zVert n) (liftV n x') :=
            (subSGraphWithZ_adj_z_liftV G W x y x').mpr (by by_cases h : v = x <;> simp [x', h])
          exact Hz.reachIn_trans (SGraph.ReachIn.step (SGraph.ReachIn.refl (liftV_ne_zVert n v).symm)
            (fun h => hx'_ne_v (liftV_inj n h)) hzx') hlift
        · have hvD : D v := hvW.elim id (fun hs => False.elim (hvS hs))
          exact Classical.byContradiction fun hnr => by
            let U' : V n → Prop := fun z => z = v
            have hU'_sub : ∀ z, U' z → W z := fun z hz => Or.inl (hz ▸ hvD)
            have hnU'w1 : ¬ U' w1 := fun h => hDisj_DT w1 ⟨h ▸ hvD, hST w1 hw1S⟩
            have hU'_le : cardV n U' ≤ 0 + 1 := by simp [U', cardV_singleton]
            let D1' := G.CompOf W U' w1
            let D2' := fun z => W z ∧ ¬ U' z ∧ ¬ D1' z
            have hnot_D1 : ∀ s, S s → s = x ∨ s = y → ¬ D1' s := by
              intro s hsS hsxy hs1
              have hlift : Hz.ReachIn (fun j => j ≠ liftV n v) (liftV n w1) (liftV n s) := by
                apply Hz.reachIn_mono _ (reachIn_lift_subSGraphWithZ G W (fun z => ¬ U' z) x y hs1)
                rintro j ⟨z, _, hnU', rfl⟩ heq
                exact hnU' (liftV_inj n heq)
              have hsz : Hz.adj (liftV n s) (zVert n) :=
                (subSGraphWithZ_adj_liftV_z G W x y s).mpr hsxy
              have hzw1 := SGraph.ReachIn.step hlift (liftV_ne_zVert n v).symm hsz
              exact hnr (Hz.reachIn_symm hzw1)
            have hS2 : 0 + 2 ≤ cardV n (fun z => U' z ∧ S z) + cardV n (fun z => S z ∧ D2' z) := by
              have hxy_sub : cardV n (fun z => z = x ∨ z = y) ≤ cardV n (fun z => S z ∧ D2' z) := by
                apply cardV_mono
                rintro z (hz | hz)
                · subst hz; exact ⟨hxS, Or.inr hxS, fun h => hDisj_DT z ⟨h ▸ hvD, hST z hxS⟩, hnot_D1 z hxS (Or.inl rfl)⟩
                · subst hz; exact ⟨hyS, Or.inr hyS, fun h => hDisj_DT z ⟨h ▸ hvD, hST z hyS⟩, hnot_D1 z hyS (Or.inr rfl)⟩
              have hu := cardV_union_disjoint (P := fun z => z = x) (Q := fun z => z = y)
                (fun _ ⟨h1, h2⟩ => hxy (h1.symm.trans h2))
              rw [cardV_singleton, cardV_singleton] at hu
              omega
            have hw1_deg : 0 + 2 ≤ cardV n (fun u => D u ∧ G.adj w1 u) + cardV n (fun u => S u ∧ G.adj w1 u) := by
              have h1 := hdeg w1 hw1S hw1x hw1y; omega
            exact G.universal_sep_contradiction hκ hTcard hDisj_DT hDisj_DO hDisj_OT hPart hNoEdge hDO_ne hkD
              hST hw1S hw1_deg U' hU'_sub hnU'w1 hU'_le hS2
      · have hc := G.connectedIn_of_touch hD_ne hST hD_touch S (fun _ h => h) ⟨x, hxS⟩
        have hnv : ¬ W v := hvW
        have hW_nv : ∀ z, W z → z ≠ v := fun z hz heq => hnv (heq ▸ hz)
        have hr : Hz.ReachIn (fun j => j ≠ liftV n v) (liftV n x) (liftV n w1) := by
          apply Hz.reachIn_mono _ (reachIn_lift_subSGraphWithZ G W (fun _ => True) x y
            (G.reachIn_mono (fun z hz => ⟨hz, trivial⟩) (hc.2 x w1 (Or.inr hxS) (Or.inr hw1S))))
          rintro j ⟨z, hzW, _, rfl⟩ heq
          exact hW_nv z hzW (liftV_inj n heq)
        have hzx : Hz.adj (zVert n) (liftV n x) :=
          (subSGraphWithZ_adj_z_liftV G W x y x).mpr (Or.inl rfl)
        exact Hz.reachIn_trans (SGraph.ReachIn.step (SGraph.ReachIn.refl (liftV_ne_zVert n v).symm)
          (fun h => (hW_nv x (Or.inr hxS)) (liftV_inj n h)) hzx) hr
  rcases hbase_cycle with ⟨C0, hz0, hw10⟩
  let rest := listOfPred (allV n) (fun v => S v ∧ v ≠ x ∧ v ≠ y ∧ v ≠ w1)
  have hrest_nd : rest.Nodup := nodup_listOfPred (nodup_allV n) _
  have hrest_spec : ∀ v, v ∈ rest ↔ S v ∧ v ≠ x ∧ v ≠ y ∧ v ≠ w1 := fun v => by
    rw [mem_listOfPred]; exact ⟨fun h => h.2, fun h => ⟨mem_allV v, h⟩⟩
  have habsorb : ∀ (l : List (V n)) (Q : V n → Prop),
      l.Nodup → (∀ v ∈ l, S v ∧ v ≠ x ∧ v ≠ y ∧ ¬ Q v) →
      (1 ≤ cardV n Q) → (∀ q, Q q → S q ∧ q ≠ x ∧ q ≠ y) →
      ∀ C : Hz.SimpleCycle, zVert n ∈ C.verts → (∀ q, Q q → liftV n q ∈ C.verts) →
      ∃ C' : Hz.SimpleCycle, zVert n ∈ C'.verts ∧ (∀ q, (Q q ∨ q ∈ l) → liftV n q ∈ C'.verts) := by
    intro l
    induction l with
    | nil =>
      intro Q _ _ _ _ C hzC hQC
      exact ⟨C, hzC, fun q hq => hQC q (hq.elim id (fun h => False.elim (List.not_mem_nil h)))⟩
    | cons w ws ih =>
      intro Q hnd hl_spec hQ1 hQ_sub C hzC hQC
      rw [List.nodup_cons] at hnd
      have hw_info := hl_spec w List.mem_cons_self
      have hws_info : ∀ v ∈ ws, S v ∧ v ≠ x ∧ v ≠ y ∧ ¬ (Q v ∨ v = w) := by
        intro v hv
        have hv' := hl_spec v (List.mem_cons_of_mem w hv)
        refine ⟨hv'.1, hv'.2.1, hv'.2.2.1, ?_⟩
        rintro (hQv | rfl)
        · exact hv'.2.2.2 hQv
        · exact hnd.1 hv
      by_cases hwC : liftV n w ∈ C.verts
      · let Q' : V n → Prop := fun q => Q q ∨ q = w
        have hQ'1 : 1 ≤ cardV n Q' := by
          have := cardV_mono (P := Q) (Q := Q') (fun _ h => Or.inl h); omega
        have hQ'_sub : ∀ q, Q' q → S q ∧ q ≠ x ∧ q ≠ y := by
          rintro q (hq | rfl); exact hQ_sub q hq; exact ⟨hw_info.1, hw_info.2.1, hw_info.2.2.1⟩
        have hQ'C : ∀ q, Q' q → liftV n q ∈ C.verts := by
          rintro q (hq | rfl); exact hQC q hq; exact hwC
        rcases ih Q' hnd.2 hws_info hQ'1 hQ'_sub C hzC hQ'C with ⟨C', hzC', hmem'⟩
        refine ⟨C', hzC', fun q hq => hmem' q ?_⟩
        rcases hq with hQ | hmem
        · exact Or.inl (Or.inl hQ)
        · rw [List.mem_cons] at hmem
          rcases hmem with rfl | hws
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr hws
      · let Q0 : Fin (2 * n + 1) → Prop := fun i => i = zVert n ∨ ∃ q, Q q ∧ i = liftV n q
        have hQ0_C : ∀ i, Q0 i → i ∈ C.verts := by
          rintro i (rfl | ⟨q, hq, rfl⟩)
          · exact hzC
          · exact hQC q hq
        let q := cardV n Q
        have hq1 : 1 ≤ q := hQ1
        have hQ0_card : cardFin (2 * n + 1) Q0 = q + 1 := by
          rw [cardFin_succ_eq_z_add_cardV]
          have hz_in : Q0 (zVert n) := Or.inl rfl
          have hlift_eq : cardV n (fun v => Q0 (liftV n v)) = q := by
            apply cardV_congr; intro v; constructor
            · rintro (hz | ⟨q', hq', heq⟩)
              · exact False.elim (liftV_ne_zVert n v hz)
              · exact liftV_inj n heq ▸ hq'
            · intro hv; exact Or.inr ⟨v, hv, rfl⟩
          simp [hz_in, hlift_eq, Nat.add_comm]
        have hsep : ∀ U : Fin (2 * n + 1) → Prop, ¬ U (liftV n w) →
            (∀ b, b ∈ C.verts → ¬ U b → ¬ Hz.ReachIn (fun j => ¬ U j) (liftV n w) b) →
            (q + 1) + 1 ≤ cardFin (2 * n + 1) U := by
          intro U hnUw hU_sep
          exact Classical.byContradiction fun hlt => by
            have hU_le : cardFin (2 * n + 1) U ≤ q + 1 := by omega
            let U' : V n → Prop := fun v => W v ∧ U (liftV n v)
            have hU'_le : cardV n U' ≤ q + 1 := by
              have hsc := cardFin_succ_eq_z_add_cardV n U
              have hm : cardV n U' ≤ cardV n (fun v => U (liftV n v)) := cardV_mono (fun _ h => h.2)
              omega
            let D1' := G.CompOf W U' w
            let D2' := fun v => W v ∧ ¬ U' v ∧ ¬ D1' v
            have hxyC := subSGraphWithZ_cycle_contains_xy G W hxy C hzC
            let Qkeep : V n → Prop := fun v => Q v ∨ v = x ∨ v = y
            have hQkeep_S : ∀ v, Qkeep v → S v := by
              rintro v (hQ | rfl | rfl); exact (hQ_sub v hQ).1; exact hxS; exact hyS
            have hQkeep_C : ∀ v, Qkeep v → liftV n v ∈ C.verts := by
              rintro v (hQ | rfl | rfl); exact hQC v hQ; exact hxyC.1; exact hxyC.2
            have hQkeep_card : cardV n Qkeep = q + 2 := by
              have h1 := cardV_union_disjoint (P := Q) (Q := fun v => v = x ∨ v = y)
                (by
                  rintro v ⟨hQ, hv | hv⟩
                  · exact (hQ_sub v hQ).2.1 hv
                  · exact (hQ_sub v hQ).2.2 hv)
              have h2 := cardV_union_disjoint (P := fun v => v = x) (Q := fun v => v = y)
                (fun _ ⟨h1, h2⟩ => hxy (h1.symm.trans h2))
              rw [cardV_singleton, cardV_singleton] at h2
              dsimp only [Qkeep, q]
              omega
            have hn_D1_keep : ∀ v, Qkeep v → ¬ U' v → ¬ D1' v := by
              intro v hvQ hnvU' hv1
              have hnvU : ¬ U (liftV n v) := fun hU => hnvU' ⟨Or.inr (hQkeep_S v hvQ), hU⟩
              have hlift : Hz.ReachIn (fun j => ¬ U j) (liftV n w) (liftV n v) := by
                apply Hz.reachIn_mono _ (reachIn_lift_subSGraphWithZ G W (fun z => ¬ U' z) x y hv1)
                rintro j ⟨z, hzW, hznU', rfl⟩ hU
                exact hznU' ⟨hzW, hU⟩
              exact hU_sep (liftV n v) (hQkeep_C v hvQ) hnvU hlift
            have hQ_d2 : q + 2 ≤ cardV n (fun v => U' v ∧ S v) + cardV n (fun v => S v ∧ D2' v) := by
              have hsub_keep : cardV n (fun v => Qkeep v ∧ ¬ U' v) ≤ cardV n (fun v => S v ∧ D2' v) := by
                apply cardV_mono
                intro v ⟨hvQ, hnvU'⟩
                exact ⟨hQkeep_S v hvQ, Or.inr (hQkeep_S v hvQ), hnvU', hn_D1_keep v hvQ hnvU'⟩
              have hsub_u : cardV n (fun v => Qkeep v ∧ U' v) ≤ cardV n (fun v => U' v ∧ S v) := by
                apply cardV_mono
                intro v ⟨hvQ, hvU'⟩
                exact ⟨hvU', hQkeep_S v hvQ⟩
              have hsp := cardV_add_compl Qkeep U'
              omega
            have hQkeep_lt_S : cardV n Qkeep < cardV n S :=
              cardV_strict_mono hQkeep_S ⟨w, fun h => by
                rcases h with hQ | rfl | rfl
                · exact hw_info.2.2.2 hQ
                · exact hw_info.2.1 rfl
                · exact hw_info.2.2.1 rfl, hw_info.1⟩
            have hw_deg : q + 2 ≤ cardV n (fun u => D u ∧ G.adj w u) + cardV n (fun u => S u ∧ G.adj w u) := by
              have hdw := hdeg w hw_info.1 hw_info.2.1 hw_info.2.2.1
              omega
            exact G.universal_sep_contradiction hκ hTcard hDisj_DT hDisj_DO hDisj_OT hPart hNoEdge hDO_ne hkD
              hST hw_info.1 hw_deg U' (fun _ h => h.1) (fun h => hnUw h.2) hU'_le hQ_d2
        rcases Hz.menger_fan (liftV n w) (fun i => i ∈ C.verts) hwC (q + 2) hsep with
          ⟨Ps, hP_spec, hP_disj⟩
        rcases Hz.fan_reroute_cycle C Q0 hQ0_C (q + 1) (by omega) hQ0_card (liftV n w) hwC Ps
          hP_spec hP_disj with ⟨C1, hwC1, hQ0C1⟩
        let Q' : V n → Prop := fun v => Q v ∨ v = w
        have hQ'1 : 1 ≤ cardV n Q' := by
          have := cardV_mono (P := Q) (Q := Q') (fun _ h => Or.inl h); omega
        have hQ'_sub : ∀ v, Q' v → S v ∧ v ≠ x ∧ v ≠ y := by
          rintro v (hv | rfl); exact hQ_sub v hv; exact ⟨hw_info.1, hw_info.2.1, hw_info.2.2.1⟩
        have hQ'C1 : ∀ v, Q' v → liftV n v ∈ C1.verts := by
          rintro v (hv | rfl)
          · exact hQ0C1 (liftV n v) (Or.inr ⟨v, hv, rfl⟩)
          · exact hwC1
        rcases ih Q' hnd.2 hws_info hQ'1 hQ'_sub C1 (hQ0C1 (zVert n) (Or.inl rfl)) hQ'C1 with
          ⟨C', hzC', hmem'⟩
        refine ⟨C', hzC', fun v hv => hmem' v ?_⟩
        rcases hv with hQ | hmem
        · exact Or.inl (Or.inl hQ)
        · rw [List.mem_cons] at hmem
          rcases hmem with rfl | hws
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr hws
  let Qinit : V n → Prop := fun v => v = w1
  rcases habsorb rest Qinit hrest_nd
    (fun v hv => ⟨(hrest_spec v).mp hv |>.1, (hrest_spec v).mp hv |>.2.1,
      (hrest_spec v).mp hv |>.2.2.1, (hrest_spec v).mp hv |>.2.2.2⟩)
    (by simp [Qinit, cardV_singleton])
    (fun v hv => by rw [hv]; exact ⟨hw1S, hw1x, hw1y⟩)
    C0 hz0 (fun v hv => by rw [hv]; exact hw10) with ⟨Cf, hzf, hCf_cov⟩
  have hw1_Cf : liftV n w1 ∈ Cf.verts := hCf_cov w1 (Or.inl rfl)
  rcases path_of_subSGraphWithZ_cycle G W hxy Cf hzf ⟨w1, Or.inr hw1S, hw1x, hw1y, hw1_Cf⟩ with
    ⟨p, hp_path, hp_len3, hp_mem⟩
  refine ⟨p, hp_path, hp_len3, fun s hsS => ?_⟩
  rw [hp_mem s]
  by_cases hsx : s = x
  · subst hsx; exact (subSGraphWithZ_cycle_contains_xy G W hxy Cf hzf).1
  · by_cases hsy : s = y
    · subst hsy; exact (subSGraphWithZ_cycle_contains_xy G W hxy Cf hzf).2
    · by_cases hsw1 : s = w1
      · subst hsw1; exact hw1_Cf
      · exact hCf_cov s (Or.inr ((hrest_spec s).mpr ⟨hsS, hsx, hsy, hsw1⟩))

/-- **Two-Side Cycle Gluing & Exact Bipartite Balance**:
Gluing `p1 ⊆ C1 ∪ S1` and `p2 ⊆ C2 ∪ S2` (`S1 ∩ S2 = {x, y}`, `S1 ∪ S2 = T`, `3 ≤ p1.length, p2.length`)
yields a cycle covering `T` whose restriction to `C1` enforces the exact part balance equations. -/
theorem glue_two_side_cycle_balance (G : BipGraph n) (hconf : G.IsCycleConformal)
    {C1 C2 T S1 S2 : V n → Prop}
    (hPart : ∀ v, C1 v ∨ C2 v ∨ T v)
    (hDisj12 : ∀ v, ¬ (C1 v ∧ C2 v))
    (hDisj1T : ∀ v, ¬ (C1 v ∧ T v))
    (hDisj2T : ∀ v, ¬ (C2 v ∧ T v))
    (hNoEdge : ∀ u v, C1 u → C2 v → ¬ G.adj u v)
    (hS1T : ∀ v, S1 v → T v) (hS2T : ∀ v, S2 v → T v)
    (hS_cov : ∀ v, T v ↔ S1 v ∨ S2 v)
    {x y : V n} (hxy : x ≠ y)
    (hS_inter : ∀ v, S1 v ∧ S2 v ↔ v = x ∨ v = y)
    {p1 p2 : List (V n)}
    (hp1 : G.IsSimplePathIn (fun v => C1 v ∨ S1 v) p1 x y) (hp1_len : 3 ≤ p1.length)
    (hp1_cov : ∀ s, S1 s → s ∈ p1)
    (hp2 : G.IsSimplePathIn (fun v => C2 v ∨ S2 v) p2 x y) (hp2_len : 3 ≤ p2.length)
    (hp2_cov : ∀ s, S2 s → s ∈ p2) :
    (isPartA x ∧ isPartA y →
      cardFin n (fun b => C1 (.inr b)) + cardFin n (fun b => S1 (.inr b)) + 1 =
      cardFin n (fun a => C1 (.inl a)) + cardFin n (fun a => S1 (.inl a))) ∧
    (isPartB x ∧ isPartB y →
      cardFin n (fun a => C1 (.inl a)) + cardFin n (fun a => S1 (.inl a)) + 1 =
      cardFin n (fun b => C1 (.inr b)) + cardFin n (fun b => S1 (.inr b))) ∧
    ((isPartA x ↔ isPartB y) →
      cardFin n (fun a => C1 (.inl a)) + cardFin n (fun a => S1 (.inl a)) =
      cardFin n (fun b => C1 (.inr b)) + cardFin n (fun b => S1 (.inr b))) := by
  let q1 := p1.dropLast
  let q2 := p2.reverse.dropLast
  let verts := q1 ++ q2
  have hq1_len : 2 ≤ q1.length := by dsimp only [q1]; rw [List.length_dropLast]; omega
  have hq2_len : 2 ≤ q2.length := by
    dsimp only [q2]; rw [List.length_dropLast, List.length_reverse]; omega
  have hq1_ne : q1 ≠ [] := by intro h; rw [h] at hq1_len; simp at hq1_len
  have hq2_ne : q2 ≠ [] := by intro h; rw [h] at hq2_len; simp at hq2_len
  have hverts_len : 4 ≤ verts.length := by
    dsimp only [verts]; rw [List.length_append]; omega
  have hp2rev_nd : p2.reverse.Nodup := nodup_reverse' hp2.2.1
  have hp2rev_fst : BipGraph.firstOpt p2.reverse = some y := by
    rw [bip_firstOpt_eq, firstOpt_reverse, ← bip_lastOpt_eq]; exact hp2.2.2.2.1
  have hp2rev_lst : BipGraph.lastOpt p2.reverse = some x := by
    rw [bip_lastOpt_eq, lastOpt_reverse, ← bip_firstOpt_eq]; exact hp2.2.2.1
  have hp2rev_ch : G.AdjChain p2.reverse := by
    have haux : ∀ l : List (V n), G.AdjChain l → G.AdjChain l.reverse := by
      intro l hc
      induction l with
      | nil => trivial
      | cons a as ih =>
        cases as with
        | nil => trivial
        | cons b bs =>
          rw [List.reverse_cons]
          apply G.adjChain_snoc _ b a
          · rw [bip_lastOpt_eq, lastOpt_reverse]; rfl
          · exact ih hc.2
          · exact G.adj_symm hc.1
    exact haux p2 hp2.2.2.2.2.2
  have hq1_nd : q1.Nodup := nodup_dropLast p1 hp1.2.1
  have hq2_nd : q2.Nodup := nodup_dropLast p2.reverse hp2rev_nd
  have hq1_ne_y : ∀ z ∈ q1, z ≠ y := fun z hz =>
    dropLast_mem_ne_last hp1.2.1 ((bip_lastOpt_eq p1).symm.trans hp1.2.2.2.1) hz
  have hq2_ne_x : ∀ z ∈ q2, z ≠ x := fun z hz =>
    dropLast_mem_ne_last hp2rev_nd ((bip_lastOpt_eq p2.reverse).symm.trans hp2rev_lst) hz
  have hverts_nd : verts.Nodup := by
    refine List.nodup_append.mpr ⟨hq1_nd, hq2_nd, fun a ha b hb hab => ?_⟩
    subst hab
    have ha1 := hp1.2.2.2.2.1 a (mem_dropLast_subset p1 ha)
    have ha2 := hp2.2.2.2.2.1 a (List.mem_reverse.mp (mem_dropLast_subset p2.reverse hb))
    rcases ha1 with hC1 | hS1 <;> rcases ha2 with hC2 | hS2
    · exact hDisj12 a ⟨hC1, hC2⟩
    · exact hDisj1T a ⟨hC1, hS2T a hS2⟩
    · exact hDisj2T a ⟨hC2, hS1T a hS1⟩
    · rcases (hS_inter a).mp ⟨hS1, hS2⟩ with rfl | rfl
      · exact hq2_ne_x a hb rfl
      · exact hq1_ne_y a ha rfl
  have hadj_snoc_last : ∀ (l : List (V n)) (e u : V n), 2 ≤ l.length → G.AdjChain l →
      GorskyKuske.lastOpt l = some e → GorskyKuske.lastOpt l.dropLast = some u → G.adj u e := by
    intro l e u hl2 hcl hle hlu
    induction l with
    | nil => simp at hl2
    | cons _ l' ihl =>
      cases l' with
      | nil => simp at hl2
      | cons c cs =>
        cases cs with
        | nil =>
          simp only [GorskyKuske.lastOpt] at hle
          simp only [List.dropLast_cons_cons, List.dropLast_singleton, GorskyKuske.lastOpt] at hlu
          cases hle; cases hlu; exact hcl.1
        | cons d ds =>
          rw [List.dropLast_cons_cons, ← bip_lastOpt_eq, lastOpt_cons_ne_nil _ _ (by simp), bip_lastOpt_eq] at hlu
          exact ihl (by simp) hcl.2 hle hlu
  have hq1_fst : GorskyKuske.firstOpt q1 = some x := by
    cases hp : p1 with
    | nil => exact False.elim (hp1.1 hp)
    | cons a as =>
      cases as with
      | nil => rw [hp] at hp1_len; simp at hp1_len
      | cons b bs =>
        have ha : a = x := by have := hp1.2.2.1; rw [hp] at this; exact Option.some.inj this
        dsimp only [q1]; rw [hp, List.dropLast_cons_cons, ha]; rfl
  have hq2_fst : GorskyKuske.firstOpt q2 = some y := by
    cases hr : p2.reverse with
    | nil => exact False.elim (by have hrl := List.length_reverse (as := p2); rw [hr] at hrl; simp at hrl; omega)
    | cons a as =>
      cases as with
      | nil => have hrl := List.length_reverse (as := p2); rw [hr] at hrl; simp at hrl; omega
      | cons b bs =>
        have ha : a = y := by
          have := (bip_firstOpt_eq p2.reverse).symm.trans hp2rev_fst
          rw [hr] at this; exact Option.some.inj this
        dsimp only [q2]; rw [hr, List.dropLast_cons_cons, ha]; rfl
  rcases (⟨_, lastOpt_getLast q1 hq1_ne⟩ : ∃ u1, GorskyKuske.lastOpt q1 = some u1) with ⟨u1, hu1⟩
  rcases (⟨_, lastOpt_getLast q2 hq2_ne⟩ : ∃ u2, GorskyKuske.lastOpt q2 = some u2) with ⟨u2, hu2⟩
  have hu1_y : G.adj u1 y :=
    hadj_snoc_last p1 y u1 (by omega) hp1.2.2.2.2.2 ((bip_lastOpt_eq p1).symm.trans hp1.2.2.2.1) hu1
  have hu2_x : G.adj u2 x :=
    hadj_snoc_last p2.reverse x u2 (by rw [List.length_reverse]; omega) hp2rev_ch
      ((bip_lastOpt_eq p2.reverse).symm.trans hp2rev_lst) hu2
  have hadjChain_lift : ∀ l1 l2 : List (V n), l1 ≠ [] → l2 ≠ [] → G.AdjChain l1 → G.AdjChain l2 →
      (∀ a b, GorskyKuske.lastOpt l1 = some a → GorskyKuske.firstOpt l2 = some b → G.adj a b) →
      G.AdjChain (l1 ++ l2) := by
    intro l1 l2 hl1 hl2 hc1 hc2 hlk
    exact G.adjChain_append_link l1 l2 hl1 hl2 hc1 hc2 (fun u v hu hv =>
      hlk u v ((bip_lastOpt_eq l1).symm.trans hu) ((bip_firstOpt_eq l2).symm.trans hv))
  have hadjChain_dropLast : ∀ l : List (V n), G.AdjChain l → G.AdjChain l.dropLast := by
    intro l hc
    induction l with
    | nil => trivial
    | cons _ as ih =>
      cases as with
      | nil => trivial
      | cons b bs =>
        cases bs with
        | nil => simp only [List.dropLast_cons_cons, List.dropLast_singleton]; trivial
        | cons c cs => exact ⟨hc.1, ih hc.2⟩
  have hq1_ch : G.AdjChain q1 := hadjChain_dropLast p1 hp1.2.2.2.2.2
  have hq2_ch : G.AdjChain q2 := hadjChain_dropLast p2.reverse hp2rev_ch
  have hverts_ch : G.AdjChain verts := by
    apply hadjChain_lift q1 q2 hq1_ne hq2_ne hq1_ch hq2_ch
    intro a b ha hb
    have ha' : a = u1 := Option.some.inj (ha.symm.trans hu1)
    have hb' : b = y := Option.some.inj (hb.symm.trans hq2_fst)
    rw [ha', hb']; exact hu1_y
  have hwrap : G.adj (verts[verts.length - 1]'(by omega)) (verts[0]'(by omega)) := by
    have hne_v : verts ≠ [] := List.ne_nil_of_length_pos (by omega)
    have h0 := firstOpt_get0 verts hne_v
    have hl := lastOpt_getLast verts hne_v
    have hfst : GorskyKuske.firstOpt verts = some x := by
      dsimp only [verts]; rw [firstOpt_append_of_ne_nil q1 q2 hq1_ne]; exact hq1_fst
    have hlst : GorskyKuske.lastOpt verts = some u2 := by
      dsimp only [verts]; rw [lastOpt_append_ne_nil q1 q2 hq1_ne hq2_ne]; exact hu2
    have h0_eq := Option.some.inj (h0.symm.trans hfst)
    have hl_eq := Option.some.inj (hl.symm.trans hlst)
    rw [h0_eq, hl_eq]; exact hu2_x
  let C := G.simpleCycleOfChain verts (by omega) hverts_nd hverts_ch hwrap
  have hT_in_C : ∀ t, T t → t ∈ C.verts := by
    intro t ht
    change t ∈ q1 ++ q2
    rw [List.mem_append]
    rcases (hS_cov t).mp ht with hS1 | hS2
    · by_cases hty : t = y
      · right; subst hty; exact mem_of_firstOpt_eq hq2_fst
      · left
        have ht_p1 := hp1_cov t hS1
        have hsnoc := dropLast_snoc_last p1 hp1.1 y ((bip_lastOpt_eq p1).symm.trans hp1.2.2.2.1)
        have h1 : t ∈ q1 ++ [y] := hsnoc ▸ ht_p1
        rw [List.mem_append, List.mem_singleton] at h1
        exact h1.resolve_right hty
    · by_cases htx : t = x
      · left; subst htx; exact mem_of_firstOpt_eq hq1_fst
      · right
        have ht_p2rev : t ∈ p2.reverse := List.mem_reverse.mpr (hp2_cov t hS2)
        have hsnoc := dropLast_snoc_last p2.reverse (by intro h; have hrl := List.length_reverse (as := p2); rw [h] at hrl; simp at hrl; omega)
          x ((bip_lastOpt_eq p2.reverse).symm.trans hp2rev_lst)
        have h2 : t ∈ q2 ++ [x] := hsnoc ▸ ht_p2rev
        rw [List.mem_append, List.mem_singleton] at h2
        exact h2.resolve_right htx
  have hC1_iff : ∀ v, C1 v → (v ∈ C.verts ↔ v ∈ p1) := by
    intro v hvC1
    change v ∈ q1 ++ q2 ↔ v ∈ p1
    have hvnq2 : v ∉ q2 := fun hq2 => by
      have hp2v := hp2.2.2.2.2.1 v (List.mem_reverse.mp (mem_dropLast_subset p2.reverse hq2))
      rcases hp2v with hC2 | hS2
      · exact hDisj12 v ⟨hvC1, hC2⟩
      · exact hDisj1T v ⟨hvC1, hS2T v hS2⟩
    have hvn_y : v ≠ y := fun h => hDisj1T v ⟨hvC1, h ▸ hS2T y (hS_inter y |>.mpr (Or.inr rfl) |>.2)⟩
    have hsnoc := dropLast_snoc_last p1 hp1.1 y ((bip_lastOpt_eq p1).symm.trans hp1.2.2.2.1)
    rw [List.mem_append]
    constructor
    · rintro (hq | hq)
      · exact mem_dropLast_subset p1 hq
      · exact False.elim (hvnq2 hq)
    · intro hpv
      have h1 : v ∈ q1 ++ [y] := hsnoc ▸ hpv
      rw [List.mem_append, List.mem_singleton] at h1
      exact Or.inl (h1.resolve_right hvn_y)
  rcases hconf C with ⟨pm⟩
  let R1 : V n → Prop := fun v => C1 v ∧ v ∉ C.verts
  have hR1_A : cardFin n (fun a => R1 (.inl a)) ≤ cardFin n (fun b => R1 (.inr b)) := by
    apply G.no_pm_of_isolated_imbalance_A pm (fun v hv => hv.2)
    intro a b ⟨haC1, _⟩ hbnC hadj
    rcases hPart (.inr b) with hC1 | hC2 | hT
    · exact ⟨hC1, hbnC⟩
    · exact False.elim (hNoEdge (.inl a) (.inr b) haC1 hC2 ((G.adj_inl_inr a b).mpr hadj))
    · exact False.elim (hbnC (hT_in_C (.inr b) hT))
  have hR1_B : cardFin n (fun b => R1 (.inr b)) ≤ cardFin n (fun a => R1 (.inl a)) := by
    apply G.no_pm_of_isolated_imbalance_B pm (fun v hv => hv.2)
    intro b a ⟨hbC1, _⟩ hanC hadj
    rcases hPart (.inl a) with hC1 | hC2 | hT
    · exact ⟨hC1, hanC⟩
    · exact False.elim (hNoEdge (.inr b) (.inl a) hbC1 hC2 ((G.adj_inr_inl b a).mpr hadj))
    · exact False.elim (hanC (hT_in_C (.inl a) hT))
  have hR1_eq : cardFin n (fun a => R1 (.inl a)) = cardFin n (fun b => R1 (.inr b)) := by omega
  have hp1_A_eq : listCard p1 isPartA =
      cardFin n (fun a => C1 (.inl a) ∧ (.inl a) ∈ C.verts) + cardFin n (fun a => S1 (.inl a)) := by
    rw [listCard_sub_cardV hp1.2.1 isPartA, cardV_eq_add]
    have hB0 : cardFin n (fun b => Sum.inr b ∈ p1 ∧ isPartA (.inr b)) = 0 :=
      cardFin_eq_zero_iff.mpr (fun b h => h.2)
    rw [hB0, Nat.add_zero]
    have hsp := cardFin_add_compl (fun a => Sum.inl a ∈ p1 ∧ isPartA (.inl a)) (fun a => C1 (.inl a))
    have hc1 : cardFin n (fun a => (Sum.inl a ∈ p1 ∧ isPartA (.inl a)) ∧ C1 (.inl a)) =
        cardFin n (fun a => C1 (.inl a) ∧ (.inl a) ∈ C.verts) :=
      cardFin_congr (fun a => ⟨fun ⟨⟨hp, _⟩, hc⟩ => ⟨hc, (hC1_iff (.inl a) hc).mpr hp⟩,
        fun ⟨hc, hcv⟩ => ⟨⟨(hC1_iff (.inl a) hc).mp hcv, trivial⟩, hc⟩⟩)
    have hc2 : cardFin n (fun a => (Sum.inl a ∈ p1 ∧ isPartA (.inl a)) ∧ ¬ C1 (.inl a)) =
        cardFin n (fun a => S1 (.inl a)) :=
      cardFin_congr (fun a => ⟨fun ⟨⟨hp, _⟩, hnC⟩ => (hp1.2.2.2.2.1 _ hp).elim (fun hc => False.elim (hnC hc)) id,
        fun hs => ⟨⟨hp1_cov _ hs, trivial⟩, fun hc => hDisj1T _ ⟨hc, hS1T _ hs⟩⟩⟩)
    omega
  have hp1_B_eq : listCard p1 isPartB =
      cardFin n (fun b => C1 (.inr b) ∧ (.inr b) ∈ C.verts) + cardFin n (fun b => S1 (.inr b)) := by
    rw [listCard_sub_cardV hp1.2.1 isPartB, cardV_eq_add]
    have hA0 : cardFin n (fun a => Sum.inl a ∈ p1 ∧ isPartB (.inl a)) = 0 :=
      cardFin_eq_zero_iff.mpr (fun a h => h.2)
    rw [hA0, Nat.zero_add]
    have hsp := cardFin_add_compl (fun b => Sum.inr b ∈ p1 ∧ isPartB (.inr b)) (fun b => C1 (.inr b))
    have hc1 : cardFin n (fun b => (Sum.inr b ∈ p1 ∧ isPartB (.inr b)) ∧ C1 (.inr b)) =
        cardFin n (fun b => C1 (.inr b) ∧ (.inr b) ∈ C.verts) :=
      cardFin_congr (fun b => ⟨fun ⟨⟨hp, _⟩, hc⟩ => ⟨hc, (hC1_iff (.inr b) hc).mpr hp⟩,
        fun ⟨hc, hcv⟩ => ⟨⟨(hC1_iff (.inr b) hc).mp hcv, trivial⟩, hc⟩⟩)
    have hc2 : cardFin n (fun b => (Sum.inr b ∈ p1 ∧ isPartB (.inr b)) ∧ ¬ C1 (.inr b)) =
        cardFin n (fun b => S1 (.inr b)) :=
      cardFin_congr (fun b => ⟨fun ⟨⟨hp, _⟩, hnC⟩ => (hp1.2.2.2.2.1 _ hp).elim (fun hc => False.elim (hnC hc)) id,
        fun hs => ⟨⟨hp1_cov _ hs, trivial⟩, fun hc => hDisj1T _ ⟨hc, hS1T _ hs⟩⟩⟩)
    omega
  have hC1_A_split := cardFin_add_compl (fun a => C1 (.inl a)) (fun a => (.inl a) ∈ C.verts)
  have hC1_B_split := cardFin_add_compl (fun b => C1 (.inr b)) (fun b => (.inr b) ∈ C.verts)
  have hbal := G.adjChain_balance p1 hp1.1 hp1.2.2.2.2.2 x y hp1.2.2.1 hp1.2.2.2.1
  dsimp only [R1] at hR1_eq
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := hbal.1 h; omega
  · have := hbal.2.1 h; omega
  · have := hbal.2.2 h; omega

/-- **Atom One-Sided Cyclability Refutation**:
Given an atom `(C1, T)` (`k ≥ 4`, `|C1| ≥ k + 1`) with `T ⊆ B` one-sided, `|C1 ∩ A| - |C1 ∩ B| = c1 ≥ 2`,
and a `Nodup` list `xs` in `T` of length `c1 + 1` satisfying `d_{C1}(xs[i]) ≥ i + 1` for `2 ≤ i`,
we can cover `xs` by a simple cycle inside `G[C1 ∪ T]`, leaving `|R1 ∩ B| > |R1 ∩ A|` in `C1 \ V(C)`,
contradicting cycle-conformality via `theorem_6_6_exact_cut_balance_id` and `no_pm_of_isolated_imbalance_B`. -/
theorem atom_one_sided_cyclability_contradiction (G : BipGraph n) {k : Nat}
    (hconf : G.IsCycleConformal) (hκ : G.HasConnectivity k) (_hk4 : 4 ≤ k)
    {C1 T : V n → Prop} (hatom : G.IsAtom k C1 T) (hkC1 : k + 1 ≤ cardV n C1)
    (hT_B : ∀ a, ¬ T (.inl a))
    {c1 : Nat} (hc1_ge2 : 2 ≤ c1)
    (hc1_eq : cardFin n (fun b => C1 (.inr b)) + c1 = cardFin n (fun a => C1 (.inl a)))
    (xs : List (V n)) (hxs_nd : xs.Nodup) (hxs_len : xs.length = c1 + 1)
    (hxs_T : ∀ x ∈ xs, T x)
    (hxs_deg : ∀ i : Fin xs.length, 2 ≤ i.1 →
      i.1 + 1 ≤ cardV n (fun u => C1 u ∧ G.adj (xs[i.1]'i.2) u)) : False := by
  rcases hatom with ⟨hTcut, hTcard, ⟨r, cd, i0, rfl⟩, hmin_atom⟩
  let C1' := cd.CompPiece i0
  change k + 1 ≤ cardV n C1' at hkC1
  have hr2 : 2 ≤ r := ComponentDecomp.two_le_of_cut G cd hTcut
  have hC1_conn : G.ConnectedIn C1' := G.compOf_connected (cd.mem i0).1 (cd.mem i0).2
  have hC1_nT : ∀ v, C1' v → ¬ T v := fun v hv => (G.compOf_subset hv).2
  have hC2_ne : ∃ v, ¬ T v ∧ ¬ C1' v := by
    let j0 : Fin r := ⟨if i0.1 = 0 then 1 else 0, by split <;> omega⟩
    have hji : j0 ≠ i0 := fun heq => by
      have hv := congrArg Fin.val heq
      dsimp only [j0] at hv
      split at hv <;> omega
    have hj0_mem : cd.CompPiece j0 (cd.reps j0) := G.compOf_mem_self (cd.mem j0).1 (cd.mem j0).2
    exact ⟨cd.reps j0, (cd.mem j0).2, fun hm => hji (cd.disjoint j0 i0 (G.compOf_trans hj0_mem (G.compOf_symm hm)))⟩
  let H := subSGraph G (fun v => C1' v ∨ T v)
  let x0 := xs[0]'(by omega)
  let x1 := xs[1]'(by omega)
  have hx01 : x0 ≠ x1 := fun heq => by
    have := nodup_getElem_inj' hxs_nd (by omega) (by omega) heq; omega
  have hx0T : T x0 := hxs_T x0 (List.getElem_mem _)
  have hx1T : T x1 := hxs_T x1 (List.getElem_mem _)
  have htouch : ∀ t, T t → ∃ u, C1' u ∧ G.adj t u := fun t ht =>
    G.min_cut_touches_every_component hκ cd hTcard hr2 t ht i0
  have hx0_deg2 : 2 ≤ cardV n (fun u => C1' u ∧ G.adj x0 u) := by
    have hexp := G.strong_atom_boundary_expansion hκ ⟨hTcut, hTcard, ⟨r, cd, i0, rfl⟩, hmin_atom⟩ hkC1
      (Y := fun v => v = x0) (fun _ hx => hx ▸ hx0T) ⟨x0, rfl⟩
    rw [cardV_singleton] at hexp
    have hcongr : cardV n (fun u => C1' u ∧ ∃ y, y = x0 ∧ G.adj y u) =
        cardV n (fun u => C1' u ∧ G.adj x0 u) :=
      cardV_congr (fun u => ⟨fun ⟨hC, _, hy, ha⟩ => ⟨hC, hy ▸ ha⟩, fun ⟨hC, ha⟩ => ⟨hC, x0, rfl, ha⟩⟩)
    dsimp only [C1'] at hcongr ⊢
    omega
  -- Helper: separator `U` of size `≤ s` breaking `w` (`d_{C1'}(w) ≥ s + 1`) from targets in `H`
  -- containing `s` targets in `T` and hitting or disconnecting `C1'` gives an atom contradiction.
  have hone_sep_contra : ∀ (s : Nat) (Q : V n → Prop) (w : V n) (U : Fin (2 * n) → Prop),
      1 ≤ s → (∀ q, Q q → T q) → cardV n Q = s → T w → ¬ Q w →
      s + 1 ≤ cardV n (fun u => C1' u ∧ G.adj w u) →
      ¬ U (encodeV n w) → cardFin (2 * n) U ≤ s →
      ((∃ vc, C1' vc ∧ U (encodeV n vc)) ∨
        ∃ ut, C1' ut ∧ ¬ U (encodeV n ut) ∧
          ¬ H.ReachIn (fun i => ¬ U i) (encodeV n w) (encodeV n ut)) →
      (∀ q, Q q → ¬ U (encodeV n q) →
        ¬ H.ReachIn (fun i => ¬ U i) (encodeV n w) (encodeV n q)) →
      False := by
    intro s Q w U hs1 hQT hQcard hwT hnwQ hw_deg hnUw hU_le hhit hQ_sep
    let U' : V n → Prop := fun v => (C1' v ∨ T v) ∧ U (encodeV n v)
    have hU'_le : cardV n U' ≤ s := by
      have h1 : cardV n U' ≤ cardV n (fun v => U (encodeV n v)) :=
        cardV_mono (fun _ hv => hv.2)
      have h2 : cardV n (fun v => U (encodeV n v)) = cardFin (2 * n) U := by
        rw [← cardFin_encodeV n (fun v => U (encodeV n v))]
        apply cardFin_congr; intro i; rw [encodeV_decodeV]
      omega
    let D1' := G.CompOf (fun v => C1' v ∨ T v) U' w
    let D2' := fun v => (C1' v ∨ T v) ∧ ¬ U' v ∧ ¬ D1' v
    have hD1'_C1_ne : ∃ u0, D1' u0 ∧ C1' u0 := by
      exact Classical.byContradiction fun hnone => by
        have hsub : cardV n (fun u => C1' u ∧ G.adj w u) ≤ cardV n U' := by
          apply cardV_mono
          intro u ⟨huC, hadj⟩
          exact Classical.byContradiction fun hnU' =>
            hnone ⟨u, G.compOf_closed (G.compOf_mem_self (Or.inr hwT) (fun h => hnUw h.2)) (Or.inl huC) hnU' hadj, huC⟩
        omega
    rcases hD1'_C1_ne with ⟨u0, hu0_1, hu0_C⟩
    have hU'_C1_ne : ∃ vC, U' vC ∧ C1' vC := by
      rcases hhit with ⟨vc, hvcC, hvcU⟩ | ⟨ut, hutC, _, hut_nr⟩
      · exact ⟨vc, ⟨Or.inl hvcC, hvcU⟩, hvcC⟩
      · exact Classical.byContradiction fun hnone => by
          have hC1_nU' : ∀ z, C1' z → ¬ U' z := fun z hz hU' => hnone ⟨z, hU', hz⟩
          have h_u0_ut : G.ReachIn (fun z => (C1' z ∨ T z) ∧ ¬ U' z) u0 ut :=
            G.reachIn_mono (fun z hz => ⟨Or.inl hz, hC1_nU' z hz⟩) (hC1_conn.2 u0 ut hu0_C hutC)
          have hw_ut : G.ReachIn (fun z => (C1' z ∨ T z) ∧ ¬ U' z) w ut := G.compOf_trans hu0_1 h_u0_ut
          have hlift : H.ReachIn (fun i => ¬ U i) (encodeV n w) (encodeV n ut) := by
            apply H.reachIn_mono _ (reachIn_lift_subSGraph G (fun z => C1' z ∨ T z) (fun z => ¬ U (encodeV n z))
              (G.reachIn_mono (fun z ⟨hzW, hnU'⟩ => ⟨hzW, fun hU => hnU' ⟨hzW, hU⟩⟩) hw_ut))
            intro i hi; rwa [encodeV_decodeV] at hi
          exact hut_nr hlift
    rcases hU'_C1_ne with ⟨vC, hvC_U', hvC_C⟩
    have hQ_d2 : s ≤ cardV n (fun v => U' v ∧ T v) + cardV n (fun v => T v ∧ D2' v) := by
      have h1 : cardV n (fun q => Q q ∧ ¬ U' q) ≤ cardV n (fun v => T v ∧ D2' v) := by
        apply cardV_mono
        intro q ⟨hqQ, hnqU'⟩
        have hnqU : ¬ U (encodeV n q) := fun hU => hnqU' ⟨Or.inr (hQT q hqQ), hU⟩
        have hnq1 : ¬ D1' q := fun hq1 => by
          have hlift : H.ReachIn (fun i => ¬ U i) (encodeV n w) (encodeV n q) := by
            apply H.reachIn_mono _ (reachIn_lift_subSGraph G (fun v => C1' v ∨ T v) (fun v => ¬ U (encodeV n v))
              (G.reachIn_mono (fun v ⟨hv, hnvU'⟩ => ⟨hv, fun hU => hnvU' ⟨hv, hU⟩⟩) hq1))
            intro i hi; rwa [encodeV_decodeV] at hi
          exact hQ_sep q hqQ hnqU hlift
        exact ⟨hQT q hqQ, Or.inr (hQT q hqQ), hnqU', hnq1⟩
      have h2 : cardV n (fun q => Q q ∧ U' q) ≤ cardV n (fun v => U' v ∧ T v) :=
        cardV_mono (fun q ⟨hqQ, hqU⟩ => ⟨hqU, hQT q hqQ⟩)
      have hsp := cardV_add_compl Q U'
      omega
    have hU'_split : cardV n U' = cardV n (fun v => U' v ∧ C1' v) + cardV n (fun v => U' v ∧ T v) := by
      have hdisj : ∀ v, ¬ ((U' v ∧ C1' v) ∧ (U' v ∧ T v)) := fun v ⟨⟨_, hC⟩, ⟨_, hT⟩⟩ => hC1_nT v hC hT
      have hu := cardV_union_disjoint hdisj
      have hc : cardV n (fun v => (U' v ∧ C1' v) ∨ (U' v ∧ T v)) = cardV n U' :=
        cardV_congr (fun v => ⟨fun h => h.elim (fun a => a.1) (fun a => a.1),
          fun hu => hu.1.elim (fun hC => Or.inl ⟨hu, hC⟩) (fun hT => Or.inr ⟨hu, hT⟩)⟩)
      omega
    let X1 : V n → Prop := fun v => (U' v ∧ C1' v) ∨ (T v ∧ ¬ (T v ∧ D2' v))
    have hdisj_X1 : ∀ v, ¬ ((U' v ∧ C1' v) ∧ (T v ∧ ¬ (T v ∧ D2' v))) := fun v ⟨⟨_, hC⟩, ⟨hT, _⟩⟩ =>
      hC1_nT v hC hT
    have hX1_sum : cardV n X1 = cardV n (fun v => U' v ∧ C1' v) + cardV n (fun v => T v ∧ ¬ (T v ∧ D2' v)) :=
      cardV_union_disjoint hdisj_X1
    have hT_sp := cardV_add_compl T (fun v => T v ∧ D2' v)
    have hTT_eq : cardV n (fun v => T v ∧ T v ∧ D2' v) = cardV n (fun v => T v ∧ D2' v) :=
      cardV_congr (fun v => ⟨fun ⟨_, a⟩ => a, fun ⟨h1, h2⟩ => ⟨h1, h1, h2⟩⟩)
    have hX1_le : cardV n X1 ≤ k := by omega
    rcases hC2_ne with ⟨w2, hw2_nT, hw2_nC1⟩
    have hstay : ∀ {a b : V n}, G.ReachIn (fun z => True ∧ ¬ X1 z) a b →
        (D1' a ∧ C1' a) → (D1' b ∧ C1' b) := by
      intro a b hr ⟨ha1, haC⟩
      induction hr with
      | refl _ => exact ⟨ha1, haC⟩
      | step h1 hz hadj ih =>
        rename_i a' z
        rcases ih with ⟨ha'1, ha'C⟩
        have hnXz : ¬ X1 z := hz.2
        have hzC : C1' z := by
          rcases cd.piece_closed i0 ha'C trivial hadj with hT | hC
          · have h2 : T z ∧ D2' z := Classical.byContradiction fun hn => hnXz (Or.inr ⟨hT, hn⟩)
            exact False.elim (h2.2.2.2 (G.compOf_closed ha'1 (Or.inr hT) h2.2.2.1 hadj))
          · exact hC
        have hnU'z : ¬ U' z := fun hUz => hnXz (Or.inl ⟨hUz, hzC⟩)
        exact ⟨G.compOf_closed ha'1 (Or.inl hzC) hnU'z hadj, hzC⟩
    have hnXu0 : ¬ X1 u0 := by
      rintro (⟨huU, _⟩ | ⟨huT, _⟩)
      · exact (G.compOf_subset hu0_1).2 huU
      · exact hC1_nT u0 hu0_C huT
    have hnXw2 : ¬ X1 w2 := by
      rintro (⟨_, hwC⟩ | ⟨hwT, _⟩)
      · exact hw2_nC1 hwC
      · exact hw2_nT hwT
    have hX1_cut : G.IsVertexCut X1 := by
      refine ⟨u0, w2, trivial, hnXu0, trivial, hnXw2, fun hreach => ?_⟩
      exact hw2_nC1 (hstay hreach ⟨hu0_1, hu0_C⟩).2
    have hX1_eq : cardV n X1 = k := by have := hκ.1 X1 hX1_cut; omega
    rcases G.exists_componentDecomp (fun _ => True) X1 with ⟨r1, ⟨cd1⟩⟩
    rcases cd1.cover u0 ⟨trivial, hnXu0⟩ with ⟨i1, hi1⟩
    have hsub_C1 : ∀ z, cd1.CompPiece i1 z → C1' z := fun z hz =>
      (hstay (G.compOf_trans (G.compOf_symm hi1) hz) ⟨hu0_1, hu0_C⟩).2
    have hnvC_in_cd1 : ¬ cd1.CompPiece i1 vC := fun hv =>
      (G.compOf_subset hv).2 (Or.inl ⟨hvC_U', hvC_C⟩)
    have hlt_atom : cardV n (cd1.CompPiece i1) < cardV n C1' :=
      cardV_strict_mono hsub_C1 ⟨vC, hnvC_in_cd1, hvC_C⟩
    have hmin_le := hmin_atom X1 r1 cd1 i1 hX1_cut hX1_eq
    dsimp only [C1'] at hlt_atom
    omega
  have hbase : ∃ C0 : H.SimpleCycle, encodeV n x0 ∈ C0.verts ∧ encodeV n x1 ∈ C0.verts := by
    refine H.menger_two_paths_of_nonadj (fun h => hx01 (encodeV_inj n h)) ?_ ?_ ?_
    · rw [subSGraph_adj_encodeV]; rintro ⟨_, _, hadj⟩
      cases hx0 : x0 with
      | inl a => exact hT_B a (hx0 ▸ hx0T)
      | inr b0 => cases hx1 : x1 with
        | inl a => exact hT_B a (hx1 ▸ hx1T)
        | inr b1 => rw [hx0, hx1] at hadj; exact G.adj_inr_inr _ _ hadj
    · rcases htouch x0 hx0T with ⟨u0, hu0C, hadj0⟩
      rcases htouch x1 hx1T with ⟨u1, hu1C, hadj1⟩
      have hru := reachIn_lift_subSGraph G (fun v => C1' v ∨ T v) (fun _ => True)
        (G.reachIn_mono (fun v hv => ⟨Or.inl hv, trivial⟩) (hC1_conn.2 u0 u1 hu0C hu1C))
      have h0u : H.adj (encodeV n x0) (encodeV n u0) := (subSGraph_adj_encodeV _ _ _ _).mpr ⟨Or.inr hx0T, Or.inl hu0C, hadj0⟩
      have h1u : H.adj (encodeV n u1) (encodeV n x1) := (subSGraph_adj_encodeV _ _ _ _).mpr ⟨Or.inl hu1C, Or.inr hx1T, G.adj_symm hadj1⟩
      have hs0 := SGraph.ReachIn.step (SGraph.ReachIn.refl (U := fun _ => True) trivial) trivial h0u
      exact SGraph.ReachIn.step (H.reachIn_trans hs0 (H.reachIn_mono (fun _ _ => trivial) hru)) trivial h1u
    · intro i hi0 hi1
      let v := decodeV n i
      have hiv : i = encodeV n v := (encodeV_decodeV n i).symm
      rw [hiv]
      have hv0 : v ≠ x0 := fun h => hi0 (hiv.trans (congrArg (encodeV n) h))
      have hv1 : v ≠ x1 := fun h => hi1 (hiv.trans (congrArg (encodeV n) h))
      by_cases hvC1 : C1' v
      · exact Classical.byContradiction fun hnr => by
          let U : Fin (2 * n) → Prop := fun j => j = encodeV n v
          have hU_le : cardFin (2 * n) U ≤ 1 := by simp [U, cardFin_singleton]
          exact hone_sep_contra 1 (fun z => z = x1) x0 U (by omega)
            (fun _ h => h ▸ hx1T) (cardV_singleton x1) hx0T hx01 (by omega)
            (fun h => hv0 (encodeV_inj n h).symm) hU_le
            (Or.inl ⟨v, hvC1, rfl⟩)
            (fun q hq _ hreach => by subst hq; exact hnr (by simpa [U, hiv] using hreach))
      · rcases htouch x0 hx0T with ⟨u0, hu0C, hadj0⟩
        rcases htouch x1 hx1T with ⟨u1, hu1C, hadj1⟩
        have hC1_nv : ∀ z, C1' z → z ≠ v := fun z hz heq => hvC1 (heq ▸ hz)
        have hru : H.ReachIn (fun j => j ≠ encodeV n v) (encodeV n u0) (encodeV n u1) := by
          apply H.reachIn_mono _ (reachIn_lift_subSGraph G (fun z => C1' z ∨ T z) (fun z => z ≠ v)
            (G.reachIn_mono (fun z hz => ⟨Or.inl hz, hC1_nv z hz⟩) (hC1_conn.2 u0 u1 hu0C hu1C)))
          intro j hj heq
          rw [← encodeV_decodeV n j] at heq
          exact hj (encodeV_inj n heq)
        have h0u : H.adj (encodeV n x0) (encodeV n u0) :=
          (subSGraph_adj_encodeV _ _ _ _).mpr ⟨Or.inr hx0T, Or.inl hu0C, hadj0⟩
        have h1u : H.adj (encodeV n u1) (encodeV n x1) :=
          (subSGraph_adj_encodeV _ _ _ _).mpr ⟨Or.inl hu1C, Or.inr hx1T, G.adj_symm hadj1⟩
        have h0_nv : encodeV n x0 ≠ encodeV n v := fun h => hv0 (encodeV_inj n h).symm
        have h1_nv : encodeV n x1 ≠ encodeV n v := fun h => hv1 (encodeV_inj n h).symm
        have hu0_nv : encodeV n u0 ≠ encodeV n v := fun h => hC1_nv u0 hu0C (encodeV_inj n h)
        exact SGraph.ReachIn.step
          (H.reachIn_trans (SGraph.ReachIn.step (SGraph.ReachIn.refl h0_nv) hu0_nv h0u) hru) h1_nv h1u
  have hexists_aC : ∀ C : H.SimpleCycle, ∃ aC : Fin n, C1' (.inl aC) ∧ encodeV n (.inl aC) ∈ C.verts := by
    intro C
    rcases simpleCycle_of_subSGraph G (fun v => C1' v ∨ T v) C with ⟨C_G, hC_W, hC_iff⟩
    have hL3 := C_G.len_ge
    have he := C_G.edges ⟨0, by omega⟩
    have h0_mem : C_G.verts[0]'(by omega) ∈ C_G.verts := List.getElem_mem _
    have h1_mem : C_G.verts[(0 + 1) % C_G.verts.length]'(Nat.mod_lt _ (by omega)) ∈ C_G.verts := List.getElem_mem _
    cases h0 : C_G.verts[0]'(by omega) with
    | inl a =>
      have haW := hC_W _ (h0 ▸ h0_mem)
      have haC1 : C1' (.inl a) := haW.elim id (fun ht => False.elim (hT_B a ht))
      exact ⟨a, haC1, (hC_iff (.inl a)).mp (h0 ▸ h0_mem)⟩
    | inr b =>
      cases h1 : C_G.verts[(0 + 1) % C_G.verts.length]'(Nat.mod_lt _ (by omega)) with
      | inl a =>
        have haW := hC_W _ (h1 ▸ h1_mem)
        have haC1 : C1' (.inl a) := haW.elim id (fun ht => False.elim (hT_B a ht))
        exact ⟨a, haC1, (hC_iff (.inl a)).mp (h1 ▸ h1_mem)⟩
      | inr b' =>
        rw [h0, h1] at he
        exact False.elim (G.adj_inr_inr _ _ he)
  have hcover_prefix : ∀ m : Nat, m + 2 ≤ xs.length →
      ∃ C : H.SimpleCycle, ∀ j : Fin xs.length, j.1 < m + 2 → encodeV n (xs[j.1]'j.2) ∈ C.verts := by
    intro m
    induction m with
    | zero =>
      intro _
      rcases hbase with ⟨C0, hc0, hc1⟩
      refine ⟨C0, fun j hj => ?_⟩
      have h01 : j.1 = 0 ∨ j.1 = 1 := by omega
      rcases h01 with h0 | h1
      · simp only [h0] at *; exact hc0
      · simp only [h1] at *; exact hc1
    | succ m ih =>
      intro hm_le
      rcases ih (by omega) with ⟨C, hC_cov⟩
      let idx := m + 2
      have hidx : idx < xs.length := by dsimp only [idx]; omega
      let w := xs[idx]'hidx
      by_cases hwC : encodeV n w ∈ C.verts
      · refine ⟨C, fun j hj => ?_⟩
        by_cases hj_lt : j.1 < idx
        · exact hC_cov j hj_lt
        · have hj_eq : j.1 = idx := by omega
          simp only [hj_eq]; exact hwC
      · let Q : V n → Prop := fun v => ∃ j : Fin xs.length, j.1 < idx ∧ v = xs[j.1]'j.2
        have hQT : ∀ q, Q q → T q := by
          rintro q ⟨j, _, rfl⟩; exact hxs_T _ (List.getElem_mem _)
        have hnwQ : ¬ Q w := by
          rintro ⟨j, hj_lt, heq⟩
          have := nodup_getElem_inj' hxs_nd hidx j.2 heq
          omega
        have hQcard : cardV n Q = idx := by
          have hle1 : cardV n Q ≤ idx := by
            rw [← List.length_finRange (n := idx), ← listCard_true (List.finRange idx)]
            dsimp only [cardV]
            let f : V n → Fin idx := fun v =>
              if hv : Q v then ⟨(Classical.choose hv).1, (Classical.choose_spec hv).1⟩ else ⟨0, by dsimp only [idx]; omega⟩
            apply listCard_le_of_inj (nodup_allV n) f Q (fun _ => True)
            · intro v _ _; exact ⟨List.mem_finRange _, trivial⟩
            · intro u _ hu v _ hv heq
              simp only [f, hu, hv, dite_true] at heq
              have hval := congrArg Fin.val heq
              have hu_sp := Classical.choose_spec hu
              have hv_sp := Classical.choose_spec hv
              rw [hu_sp.2, hv_sp.2]
              have hfin : Classical.choose hu = Classical.choose hv := Fin.ext hval
              rw [hfin]
          have hle2 : idx ≤ cardV n Q := by
            rw [← List.length_finRange (n := idx), ← listCard_true (List.finRange idx)]
            dsimp only [cardV]
            let g : Fin idx → V n := fun j => xs[j.1]'(by omega)
            apply listCard_le_of_inj (List.nodup_finRange idx) g (fun _ => True) Q
            · intro j _ _
              exact ⟨mem_allV _, ⟨⟨j.1, by omega⟩, j.2, rfl⟩⟩
            · intro j1 _ _ j2 _ _ heq
              exact Fin.ext (nodup_getElem_inj' hxs_nd (by omega) (by omega) heq)
          omega
        have hw_deg : idx + 1 ≤ cardV n (fun u => C1' u ∧ G.adj w u) :=
          hxs_deg ⟨idx, hidx⟩ (by dsimp only [idx]; omega)
        let Q_enc : Fin (2 * n) → Prop := fun i => ∃ q, Q q ∧ i = encodeV n q
        have hQ_enc_C : ∀ i, Q_enc i → i ∈ C.verts := by
          rintro i ⟨q, ⟨j, hj, rfl⟩, rfl⟩
          exact hC_cov j hj
        have hQ_enc_card : cardFin (2 * n) Q_enc = idx := by
          rw [← hQcard, ← cardFin_encodeV n Q]
          apply cardFin_congr; intro i; constructor
          · rintro ⟨q, hq, rfl⟩; rw [decodeV_encodeV]; exact hq
          · intro hq; exact ⟨decodeV n i, hq, (encodeV_decodeV n i).symm⟩
        have hsep : ∀ U : Fin (2 * n) → Prop, ¬ U (encodeV n w) →
            (∀ b, b ∈ C.verts → ¬ U b → ¬ H.ReachIn (fun j => ¬ U j) (encodeV n w) b) →
            idx + 1 ≤ cardFin (2 * n) U := by
          intro U hnUw hU_sep
          exact Classical.byContradiction fun hlt => by
            have hU_le : cardFin (2 * n) U ≤ idx := by omega
            rcases hexists_aC C with ⟨aC, haC_C1, haC_C⟩
            have hhit : (∃ vc, C1' vc ∧ U (encodeV n vc)) ∨
                ∃ ut, C1' ut ∧ ¬ U (encodeV n ut) ∧
                  ¬ H.ReachIn (fun i => ¬ U i) (encodeV n w) (encodeV n ut) := by
              by_cases haU : U (encodeV n (.inl aC))
              · exact Or.inl ⟨.inl aC, haC_C1, haU⟩
              · exact Or.inr ⟨.inl aC, haC_C1, haU, hU_sep (encodeV n (.inl aC)) haC_C haU⟩
            exact hone_sep_contra idx Q w U (by dsimp only [idx]; omega) hQT hQcard (hxs_T _ (List.getElem_mem _))
              hnwQ hw_deg hnUw hU_le hhit (fun q ⟨j, hj, hqj⟩ hnqU =>
                hU_sep (encodeV n q) (hqj ▸ hC_cov j hj) hnqU)
        rcases H.menger_fan (encodeV n w) (fun i => i ∈ C.verts) hwC (idx + 1) hsep with
          ⟨Ps, hP_spec, hP_disj⟩
        rcases H.fan_reroute_cycle C Q_enc hQ_enc_C idx (by dsimp only [idx]; omega) hQ_enc_card
          (encodeV n w) hwC Ps hP_spec hP_disj with ⟨C1, hwC1, hQ_C1⟩
        refine ⟨C1, fun j hj => ?_⟩
        by_cases hj_lt : j.1 < idx
        · exact hQ_C1 (encodeV n (xs[j.1]'j.2)) ⟨xs[j.1]'j.2, ⟨j, hj_lt, rfl⟩, rfl⟩
        · have hj_eq : j.1 = idx := by omega
          simp only [hj_eq]; exact hwC1
  rcases hcover_prefix (c1 - 1) (by omega) with ⟨Cf, hCf_cov⟩
  rcases simpleCycle_of_subSGraph G (fun v => C1' v ∨ T v) Cf with ⟨C_G, hC_G_W, hC_G_iff⟩
  have hxs_CG : ∀ x ∈ xs, x ∈ C_G.verts := by
    intro x hx
    rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
    exact (hC_G_iff _).mpr (hCf_cov ⟨j, hj⟩ (by omega))
  have hxs_B : c1 + 1 ≤ cardFin n (fun b => T (.inr b) ∧ (.inr b) ∈ C_G.verts) := by
    have hlhs : c1 + 1 = listCard (List.finRange xs.length) (fun _ => True) := by
      rw [listCard_true, List.length_finRange, hxs_len]
    rw [hlhs]
    let g : Fin xs.length → Fin n := fun j =>
      match xs[j.1]'j.2 with
      | .inl a => ⟨0, by have := a.2; omega⟩
      | .inr b => b
    have hg_eq : ∀ j : Fin xs.length, xs[j.1]'j.2 = .inr (g j) := fun j => by
      have hTj := hxs_T _ (List.getElem_mem j.2)
      cases hx : xs[j.1]'j.2 with
      | inl a => exact False.elim (hT_B a (hx ▸ hTj))
      | inr b => simp [g, hx]
    dsimp only [cardFin]
    apply listCard_le_of_inj (List.nodup_finRange xs.length) g
    · intro j _ _
      refine ⟨List.mem_finRange _, ?_, ?_⟩
      · rw [← hg_eq j]; exact hxs_T _ (List.getElem_mem j.2)
      · rw [← hg_eq j]; exact hxs_CG _ (List.getElem_mem j.2)
    · intro j1 _ _ j2 _ _ heq
      have hv : xs[j1.1]'j1.2 = xs[j2.1]'j2.2 := by rw [hg_eq j1, hg_eq j2, heq]
      exact Fin.ext (nodup_getElem_inj' hxs_nd j1.2 j2.2 hv)
  have hclosed : ∀ x y, C1' x → G.adj x y → C1' y ∨ T y := fun x y hx hadj =>
    (cd.piece_closed i0 hx trivial hadj).elim Or.inr Or.inl
  have hbal := G.theorem_6_6_exact_cut_balance_id T C1' hC1_nT hclosed C_G
  dsimp only at hbal
  let C1'A : V n → Prop := fun x => match x with | .inl a => C1' (.inl a) | .inr _ => False
  let TA : V n → Prop := fun x => match x with | .inl a => T (.inl a) | .inr _ => False
  let TB : V n → Prop := fun x => match x with | .inl _ => False | .inr b => T (.inr b)
  let C1'B : V n → Prop := fun x => match x with | .inl _ => False | .inr b => C1' (.inr b)
  have hTA_zero : G.cycCross C_G TA C1'B = 0 := by
    have hcon : G.cycCross C_G TA C1'B = G.cycCross C_G TA (fun y => ¬ TA y) := by
      apply G.cycCross_congr_adj C_G TA
      · intro u _ _; cases u with
        | inl a => simp [TA, hT_B a]
        | inr _ => simp [TA]
      · intro _ v _; cases v with
        | inl a => simp [TA, hT_B a]
        | inr _ => simp [TA]
    have hTA_ind : ∀ u v, TA u → G.adj u v → ¬ TA v := by
      intro u _ hu; cases u with
      | inl a => exact False.elim (hT_B a hu)
      | inr _ => exact False.elim hu
    have hind := G.cycCross_indep_compl C_G TA hTA_ind
    have hz : cardV n (fun x => x ∈ C_G.verts ∧ TA x) = 0 := by
      apply cardV_eq_zero_iff.mpr
      rintro x ⟨_, hx⟩
      cases x with
      | inl a => exact hT_B a hx
      | inr _ => exact hx
    omega
  have hTB_eq : G.cycCross C_G TB C1'A = 2 * cardFin n (fun b => T (.inr b) ∧ (.inr b) ∈ C_G.verts) := by
    have hcon : G.cycCross C_G TB C1'A = G.cycCross C_G TB (fun y => ¬ TB y) := by
      unfold cycCross
      have hL3 := C_G.len_ge
      congr 1
      · apply finSum_congr; intro i
        have hv := hC_G_W _ (List.getElem_mem (Nat.mod_lt (i.1 + 1) (by omega)))
        have he := C_G.edges i
        cases huc : C_G.verts[i.1]'i.2 with
        | inl _ => simp [TB]
        | inr bu => cases hvc : C_G.verts[(i.1 + 1) % C_G.verts.length]'(Nat.mod_lt _ (by omega)) with
          | inr _ =>
            rw [huc, hvc] at he; exact False.elim (G.adj_inr_inr _ _ he)
          | inl av =>
            rw [hvc] at hv
            have hC1_v : C1' (.inl av) := hv.elim id (fun ht => False.elim (hT_B av ht))
            simp [TB, C1'A, hC1_v]
      · apply finSum_congr; intro i
        have hu := hC_G_W _ (List.getElem_mem i.2)
        have he := C_G.edges i
        cases hvc : C_G.verts[(i.1 + 1) % C_G.verts.length]'(Nat.mod_lt _ (by omega)) with
        | inl _ => simp [TB]
        | inr bv => cases huc : C_G.verts[i.1]'i.2 with
          | inr _ =>
            rw [huc, hvc] at he; exact False.elim (G.adj_inr_inr _ _ he)
          | inl au =>
            rw [huc] at hu
            have hC1_u : C1' (.inl au) := hu.elim id (fun ht => False.elim (hT_B au ht))
            simp [TB, C1'A, hC1_u]
    have hTB_ind : ∀ u v, TB u → G.adj u v → ¬ TB v := by
      intro u v hu hadj; cases u with
      | inl _ => exact False.elim hu
      | inr b => cases v with
        | inl _ => exact id
        | inr _ => exact False.elim (G.adj_inr_inr _ _ hadj)
    have hind := G.cycCross_indep_compl C_G TB hTB_ind
    have hTB_card : cardV n (fun x => x ∈ C_G.verts ∧ TB x) =
        cardFin n (fun b => T (.inr b) ∧ (.inr b) ∈ C_G.verts) := by
      rw [cardV_eq_add]
      have hA0 : cardFin n (fun a => Sum.inl a ∈ C_G.verts ∧ TB (.inl a)) = 0 :=
        cardFin_eq_zero_iff.mpr (fun _ h => h.2)
      rw [hA0, Nat.zero_add]
      exact cardFin_congr (fun b => ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩)
    omega
  change 2 * cardFin n (fun b => C1' (.inr b) ∧ (.inr b) ∈ C_G.verts) + G.cycCross C_G TB C1'A =
      2 * cardFin n (fun a => C1' (.inl a) ∧ (.inl a) ∈ C_G.verts) + G.cycCross C_G TA C1'B at hbal
  have hdiff : cardFin n (fun b => C1' (.inr b) ∧ (.inr b) ∈ C_G.verts) + c1 + 1 ≤
      cardFin n (fun a => C1' (.inl a) ∧ (.inl a) ∈ C_G.verts) := by omega
  let R1 : V n → Prop := fun v => C1' v ∧ v ∉ C_G.verts
  have hspA := cardFin_add_compl (fun a => C1' (.inl a)) (fun a => (.inl a) ∈ C_G.verts)
  have hspB := cardFin_add_compl (fun b => C1' (.inr b)) (fun b => (.inr b) ∈ C_G.verts)
  have hR1_imb : cardFin n (fun a => R1 (.inl a)) + 1 ≤ cardFin n (fun b => R1 (.inr b)) := by
    dsimp only [R1]; change cardFin n (fun b => C1' (.inr b)) + c1 = cardFin n (fun a => C1' (.inl a)) at hc1_eq
    omega
  rcases hconf C_G with ⟨pm⟩
  have hR1_B : cardFin n (fun b => R1 (.inr b)) ≤ cardFin n (fun a => R1 (.inl a)) := by
    apply G.no_pm_of_isolated_imbalance_B pm (fun _ hv => hv.2)
    intro b a ⟨hbC1, _⟩ hanC hadj
    rcases cd.piece_closed i0 hbC1 trivial ((G.adj_inl_inr a b).mpr hadj |> G.adj_symm) with hT | hC1
    · exact False.elim (hT_B a hT)
    · exact ⟨hC1, hanC⟩
  omega

end PathExtensionSection
end BipGraph
end GorskyKuske
