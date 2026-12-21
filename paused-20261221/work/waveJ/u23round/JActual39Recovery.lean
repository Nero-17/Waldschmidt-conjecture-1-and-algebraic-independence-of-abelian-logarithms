import Mathlib
namespace Q484.Rank
theorem actual39_entry_span
    {K : Type*} [Field K] [CharZero K] {s n m : ℕ}
    (M : Fin s → Matrix (Fin n) (Fin m) ℚ)
    (L : Fin s → Fin n × Fin m → ℚ)
    (hL : ∀ i j, (∑ z : Fin n × Fin m, L i z * M j z.1 z.2) =
      if i = j then 1 else 0)
    (c : Fin s → K) (y : Fin n × Fin m → K)
    (hy : ∀ z, y z = ∑ i, M i z.1 z.2 • c i) :
    (∀ i, c i = ∑ z, L i z • y z) ∧
    Submodule.span ℚ (Set.range c) = Submodule.span ℚ (Set.range y) := by
  have hc (i : Fin s) : c i = ∑ z, L i z • y z := by
    symm
    calc
      (∑ z, L i z • y z) =
          ∑ z : Fin n × Fin m, ∑ j : Fin s,
            (L i z * M j z.1 z.2) • c j := by
        simp only [hy, Finset.smul_sum, mul_smul]
      _ = ∑ j : Fin s, ∑ z : Fin n × Fin m,
            (L i z * M j z.1 z.2) • c j := by rw [Finset.sum_comm]
      _ = ∑ j : Fin s, (if i = j then (1 : ℚ) else 0) • c j := by
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [← Finset.sum_smul, hL i j]
      _ = c i := by simp [ite_smul]
  refine ⟨hc, le_antisymm ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [hc i]
    exact Submodule.sum_mem _ fun z _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨z, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨z, rfl⟩
    rw [hy z]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
end Q484.Rank
