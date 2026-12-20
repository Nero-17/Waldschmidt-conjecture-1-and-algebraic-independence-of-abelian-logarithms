import Mathlib

namespace Q484.Crystal

theorem exceptionNeroSquareTransfer {ι F L : Type} [Fintype ι]
    [Field F] [Algebra F ℂ] [Field L] (τ : F →+* L)
    (a : ι → F) (v : ι → Fin 2 → F)
    (zero : ∀ δ : ℂ, ∑ i, algebraMap F ℂ (a i) *
      (δ * algebraMap F ℂ (v i 0)) * (δ * algebraMap F ℂ (v i 1)) = 0)
    (t s : L) (hs : s ≠ 0) :
    ∑ i, τ (a i) * (s * (t * τ (v i 0))) * (s⁻¹ * (t * τ (v i 1))) = 0 := by
  have base : ∑ i, a i * v i 0 * v i 1 = 0 := by
    apply (algebraMap F ℂ).injective
    simpa only [map_sum, map_mul, map_zero, one_mul] using zero 1
  have target := congrArg τ base
  simp only [map_sum, map_mul, map_zero] at target
  calc
    _ = t^2 * ∑ i, τ (a i) * τ (v i 0) * τ (v i 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
      <;> ring
    _ = 0 := by rw [target, mul_zero]

#print axioms exceptionNeroSquareTransfer
end Q484.Crystal
