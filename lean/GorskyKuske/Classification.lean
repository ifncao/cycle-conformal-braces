import GorskyKuske.CycleHall
import GorskyKuske.StrongConjecture

/-! Both directions of the classification, including existence of its complete examples. -/

namespace GorskyKuske.BipGraph

variable {n : Nat}

private def swapValues (x y z : Fin n) : Fin n :=
  if z = x then y else if z = y then x else z

private theorem swapValues_twice (x y z : Fin n) :
    swapValues x y (swapValues x y z) = z := by
  by_cases hx : z = x
  · subst z
    by_cases hy : y = x
    · subst y; simp [swapValues]
    · simp [swapValues, hy]
  · by_cases hy : z = y
    · subst z
      simp [swapValues, hx]
    · simp [swapValues, hx, hy]

/-- Extend a partial bijection by induction, exchanging two images for each new pair. -/
private theorem extend_pairs (pairs : List (Fin n × Fin n))
    (left : (pairs.map Prod.fst).Nodup) (right : (pairs.map Prod.snd).Nodup) :
    ∃ f : Fin n → Fin n, (∀ a b, f a = f b → a = b) ∧
      (∀ b, ∃ a, f a = b) ∧ ∀ e ∈ pairs, f e.1 = e.2 := by
  induction pairs with
  | nil => exact ⟨id, fun _ _ eq => eq, fun b => ⟨b, rfl⟩, by simp⟩
  | cons e rest ih =>
    obtain ⟨noLeft, leftRest⟩ := List.nodup_cons.mp left
    obtain ⟨noRight, rightRest⟩ := List.nodup_cons.mp right
    obtain ⟨f, inj, onto, keep⟩ := ih leftRest rightRest
    let swap := swapValues (f e.1) e.2
    have undo (z) : swap (swap z) = z := swapValues_twice _ _ _
    refine ⟨fun a => swap (f a), ?_, ?_, ?_⟩
    · intro a b eq
      apply inj
      exact (undo _).symm.trans ((congrArg swap eq).trans (undo _))
    · intro b
      obtain ⟨a, eq⟩ := onto (swap b)
      exact ⟨a, (congrArg swap eq).trans (undo b)⟩
    · intro p mem
      rcases List.mem_cons.mp mem with rfl | hp
      · simp [swap, swapValues]
      · have h1 : f p.1 ≠ f e.1 := fun eq =>
          noLeft (inj _ _ eq ▸ List.mem_map_of_mem (f := Prod.fst) hp)
        have h2 : f p.1 ≠ e.2 := fun eq =>
          noRight (((keep p hp).symm.trans eq) ▸ List.mem_map_of_mem (f := Prod.snd) hp)
        simpa [swap, swapValues, h1, h2] using keep p hp

theorem isBrace_of_complete {G : BipGraph n} (hn : 2 ≤ n) (complete : G.IsCompleteBipartite) :
    G.IsBrace := by
  let z : Fin n := ⟨0, by omega⟩
  have reach (v : V n) : G.ReachIn (fun _ => True) (.inl z) v := by
    cases v with
    | inr b => exact .step (.refl trivial) trivial (complete z b)
    | inl a =>
      have first : G.ReachIn (fun _ => True) (.inl z) (.inr z) :=
        .step (.refl trivial) trivial (complete z z)
      exact .step first trivial (complete a z)
  refine ⟨⟨⟨.inl z, trivial⟩, fun u v _ _ => G.reachIn_trans (G.reachIn_symm (reach u)) (reach v)⟩, ?_⟩
  by_cases small : n = 2
  · exact Or.inl ⟨small, complete⟩
  refine Or.inr ⟨by omega, ⟨⟨id, fun a _ => ⟨trivial, complete a a⟩,
    fun _ _ _ _ eq => eq, fun b _ => ⟨b, trivial, rfl⟩⟩⟩, ?_⟩
  intro pairs _ matching
  obtain ⟨f, inj, onto, keep⟩ := extend_pairs pairs matching.1 matching.2.1
  refine ⟨⟨f, fun a _ => ⟨trivial, complete a (f a)⟩, fun a b _ _ => inj a b, ?_⟩, keep⟩
  intro b _
  obtain ⟨a, eq⟩ := onto b
  exact ⟨a, trivial, eq⟩

/-- A finite balanced simple bipartite graph with at least four vertices is a
cycle-conformal brace exactly when it has every cross edge. -/
theorem cycle_conformal_brace_iff_complete (G : BipGraph n) (hn : 2 ≤ n) :
    G.IsBrace ∧ G.IsCycleConformal ↔ G.IsCompleteBipartite :=
  ⟨fun h => G.theorem_strong_gorsky_kuske_full h.1 h.2,
   fun h => ⟨isBrace_of_complete hn h, isCycleConformal_of_complete h⟩⟩

end GorskyKuske.BipGraph
