import Q484.Division.Open

namespace Q484.Crystal.NeroFirstCopy

theorem firstDeuringRealVeluGroundField23 (F : Type) [Field F]
    {L I : Type} [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [Finite I]
    (G : I → Type) [∀ i, AddCommGroup (G i)]
    [∀ i, Finite {P : G i // (4900 : ℕ) • P = 0}]
    (coord : ∀ i, G i → Bool → L) :
    ∃ D : IntermediateField F L, FiniteDimensional F D ∧
      ∀ i (P : G i), (4900 : ℕ) • P = 0 →
        ∀ b, ∃ a : D, algebraMap D L a = coord i P b := by
  classical
  let read : (Σ i, {P : G i // (4900 : ℕ) • P = 0} × Bool) → L :=
    fun t => coord t.1 t.2.1.val t.2.2
  let coords := (Set.finite_range read).toFinset
  let D := IntermediateField.adjoin F (↑coords : Set L)
  have dim : FiniteDimensional F D := IntermediateField.finiteDimensional_adjoin
    fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := F) x).isIntegral
  refine ⟨D, dim, ?_⟩
  intro i P h b
  have mem : coord i P b ∈ (↑coords : Set L) := by
    change coord i P b ∈ (Set.finite_range read).toFinset
    rw [Set.Finite.mem_toFinset]
    exact ⟨⟨i, ⟨P, h⟩, b⟩, rfl⟩
  exact ⟨⟨coord i P b, IntermediateField.subset_adjoin F _ mem⟩, rfl⟩

#print axioms firstDeuringRealVeluGroundField23
end Q484.Crystal.NeroFirstCopy
