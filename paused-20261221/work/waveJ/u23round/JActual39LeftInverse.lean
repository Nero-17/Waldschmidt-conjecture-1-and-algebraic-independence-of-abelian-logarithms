import JActual39Recovery
import Q484.TenBridge.Ganz
namespace Q484.Rank
theorem actual39_basis_recovery {s n m : ℕ}
    (V : Submodule ℚ (Fin n × Fin m → ℚ))
    (b : Module.Basis (Fin s) ℚ V)
    {K : Type} [Field K] [CharZero K] (c : Fin s → K) (y : Fin n × Fin m → K)
    (hy : ∀ z, y z = ∑ i, (b i).val z • c i) :
    Submodule.span ℚ (Set.range c) = Submodule.span ℚ (Set.range y) := by
  classical
  obtain ⟨W, hW⟩ := V.exists_isCompl
  let π : (Fin n × Fin m → ℚ) →ₗ[ℚ] V := V.projectionOnto W hW
  have hπ (v : V) : π v.val = v := by simp [π]
  let f : Fin s → (Fin n × Fin m → ℚ) →ₗ[ℚ] ℚ := fun i => (b.coord i).comp π
  refine (actual39_entry_span (ganzFamily b) (fun i z => f i (Pi.single z 1)) ?_ c y hy).2
  intro i j
  have hdecomp :
      (∑ z, (b j).val z • (Pi.single z 1 : Fin n × Fin m → ℚ)) = (b j).val := by
    funext z
    rw [Finset.sum_apply]
    simp [Pi.single_apply]
  change (∑ z, f i (Pi.single z 1) * (b j).val z) = _
  calc
    _ = ∑ z, f i ((b j).val z • (Pi.single z 1 : Fin n × Fin m → ℚ)) := by
      refine Finset.sum_congr rfl ?_
      intro z _
      rw [map_smul, smul_eq_mul, mul_comm]
    _ = f i (b j).val := by rw [← map_sum, hdecomp]
    _ = b.coord i (b j) := by
      change b.coord i (π (b j).val) = _
      rw [hπ]
    _ = if i = j then 1 else 0 := by
      simp [Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]
end Q484.Rank
