import Mathlib

namespace Q484.Crystal

theorem exceptionNeroTop {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (x : Fin (n+1) → K) (hx : Function.Injective x)
    (A : Fin (n+1) → V) (U : K → V)
    (hU : ∀ t, U t = ∑ j, t ^ j.val • A j) :
    A (Fin.last n) ∈ Submodule.span K (Set.range U) := by
  classical
  let D := Matrix.vandermonde x
  have hD : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D
    (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hx))
  have he : ∑ i, D⁻¹ (Fin.last n) i • U (x i) = A (Fin.last n) := by
    simp only [hU, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    change ∑ j, (D⁻¹ * D) (Fin.last n) j • A j = _
    simp [hD, Matrix.one_apply]
  rw [← he]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x i, rfl⟩)

end Q484.Crystal
