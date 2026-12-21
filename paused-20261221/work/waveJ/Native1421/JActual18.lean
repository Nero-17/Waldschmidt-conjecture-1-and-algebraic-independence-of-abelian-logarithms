import Mathlib
namespace Q484.Native1421
theorem markedCenterNormalization {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (ε ε' : K) (hε' : ε' ≠ 0) (B : V →ₗ[K] V →ₗ[K] K)
    (v u : V) (x Z c : K) :
    Z + ε' * (((ε / ε') • B) v u) + x * c = Z + ε * B v u + x * c := by
  simp only [LinearMap.smul_apply, smul_eq_mul]
  field_simp
  <;> ring
end Q484.Native1421
