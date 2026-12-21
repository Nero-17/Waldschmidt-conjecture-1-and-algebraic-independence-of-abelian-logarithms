import JSAppSelector
namespace Q484.Crystal.NeroFirstCopy
open scoped Classical

theorem parentEdgesReachable {V : Type} [Fintype V] [DecidableEq V]
    (parent : V → V) (root : V) (depth : V → ℕ)
    (hd : ∀ v, v ≠ root → depth (parent v) < depth v) :
    ∀ v, Relation.ReflTransGen
      (fun a b => ∃ k ∈ Finset.univ.erase root,
        (k = a ∧ parent k = b) ∨ (k = b ∧ parent k = a)) root v := by
  intro v
  induction v using WellFounded.induction (measure depth).wf with
  | h v ih =>
    by_cases hv : v = root
    · subst v
      exact .refl
    · exact .tail (ih (parent v) (hd v hv))
        ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩, Or.inr ⟨rfl, rfl⟩⟩

theorem parent_contraction25 {V S α : Type}
    [Fintype V] [Fintype α] [Nonempty S] [DecidableEq V]
    (e : S → V) (y : S → α) (parent : V → V) (root : V) (depth : V → ℕ)
    (hd : ∀ v, v ≠ root → depth (parent v) < depth v) :
    (∑ f : V → α, if f ∘ e = y then
      (∏ k ∈ Finset.univ.erase root,
        if f k = f (parent k) then (1 : ℝ) else 0) else 0) =
      if ∀ i j, y i = y j then (1 : ℝ) else 0 := by
  exact selector_contraction25 e y (Finset.univ.erase root) id parent root
    (parentEdgesReachable parent root depth hd)
end Q484.Crystal.NeroFirstCopy
