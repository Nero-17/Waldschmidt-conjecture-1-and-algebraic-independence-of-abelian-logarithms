import Mathlib
namespace Q484.Native1421
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
theorem markedCenterComposition (B : V →ₗ[K] V →ₗ[K] K)
    (ε : K) (n₀ : ℤ) (vi ui uj wj : V) (Z x c d : K) :
    Z + ε * B vi uj + x * c + ε * B (vi + ((n₀ : K) * x) • ui) wj + x * d =
    Z + ε * B vi (uj + wj) + x * (c + d + ε * (n₀ : K) * B ui wj) := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring
theorem markedCenterInverse (B : V →ₗ[K] V →ₗ[K] K)
    (ε : K) (n₀ : ℤ) (vi ui uj : V) (Z x c : K) :
    Z + ε * B vi uj + x * c + ε * B (vi + ((n₀ : K) * x) • ui) (-uj) +
      x * (-c + ε * (n₀ : K) * B ui uj) = Z := by
  rw [markedCenterComposition]
  simp only [add_neg_cancel, map_zero, map_neg]
  ring
end Q484.Native1421
