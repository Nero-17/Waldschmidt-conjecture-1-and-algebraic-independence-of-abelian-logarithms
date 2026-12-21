import JZTowerDeleted
namespace Q484.HeightGrid
open scoped Classical

/-- Select exactly the rows that fail at least one simultaneous bound.
    At a receiving place or a place outside the support this gives the empty set. -/
theorem towerExactBadFamily {G V S : Type} (t : G → ℕ)
    (support receivers : G → Finset V) (c : ℕ)
    (good : ∀ g, V → Fin (t g) → S → Prop)
    (allgood : ∀ g v, v ∉ support g ∨ v ∈ receivers g → ∀ i s, good g v i s)
    (cover : ∀ g v, v ∈ support g → v ∉ receivers g →
      ∃ rows : Finset (Fin (t g)), rows.card ≤ c ∧
        ∀ i ∉ rows, ∀ s, good g v i s) :
    ∃ bad : ∀ g, V → Finset (Fin (t g)),
      (∀ g v, (bad g v).card ≤ c) ∧
      (∀ g v, v ∉ support g → bad g v = ∅) ∧
      (∀ g v, v ∈ receivers g → bad g v = ∅) ∧
      (∀ g v i, i ∉ bad g v ↔ ∀ s, good g v i s) := by
  let bad := fun g v => Finset.univ.filter (fun i : Fin (t g) => ¬ ∀ s, good g v i s)
  have outside : ∀ g v i, i ∉ bad g v ↔ ∀ s, good g v i s := by
    intro g v i
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
  have empty : ∀ g v, v ∉ support g ∨ v ∈ receivers g → bad g v = ∅ := by
    intro g v hv
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i
    exact (outside g v i).mpr (allgood g v hv i)
  refine ⟨bad, ?_, fun g v h => empty g v (.inl h),
    fun g v h => empty g v (.inr h), outside⟩
  intro g v
  by_cases h : v ∉ support g ∨ v ∈ receivers g
  · rw [empty g v h]
    simp
  push Not at h
  obtain ⟨rows, hc, hr⟩ := cover g v h.1 h.2
  refine (Finset.card_le_card ?_).trans hc
  intro i hi
  by_contra hout
  exact (outside g v i).mpr (hr i hout) hi
end Q484.HeightGrid
