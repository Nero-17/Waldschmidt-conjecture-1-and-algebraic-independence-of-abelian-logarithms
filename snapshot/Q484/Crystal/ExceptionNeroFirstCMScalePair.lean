import Q484.Crystal.ExceptionNeroFirstCMShiftCurveN7
namespace Q484.Crystal.NeroFirstCopy
open Module
set_option maxHeartbeats 1200000

theorem firstCMScalePair {K H G : Type} [Field K]
    [AddCommGroup H] [Module K H] [AddCommGroup G] [Module K G]
    (e : (K × K) ≃ₗ[K] H) (π : K) (hne : π ≠ 0)
    (b : Basis (Fin 2) K H)
    (h0 : b 0 = π⁻¹ • e (1,0))
    (h1 : b 1 = π⁻¹ • e (1,0) + π • e (0,1))
    (x : H ≃ₗ[K] G) (cup : G →ₗ[K] G →ₗ[K] K) (alt : ∀ z, cup z z = 0) :
    cup (x (b 0)) (x (b 1)) = cup (x (e (1,0))) (x (e (0,1))) := by
  rw [h0, h1, map_add, map_add, alt, zero_add]
  rw [map_smul, map_smul, map_smul, LinearMap.smul_apply, map_smul]
  simp only [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

theorem firstCMScalePairComp {K H G : Type} [Field K]
    [AddCommGroup H] [Module K H] [AddCommGroup G] [Module K G]
    (e : (K × K) ≃ₗ[K] H) (π : K) (hne : π ≠ 0)
    (b : Basis (Fin 2) K H)
    (h0 : b 0 = π⁻¹ • e (1,0))
    (h1 : b 1 = π⁻¹ • e (1,0) + π • e (0,1))
    (x : H ≃ₗ[K] G) (cup : G →ₗ[K] G →ₗ[K] K) (alt : ∀ z, cup z z = 0)
    (pair : H →ₗ[K] H →ₗ[K] K) (comp : ∀ u v, cup (x u) (x v) = pair u v)
    (normal : pair (e (1,0)) (e (0,1)) = 1) :
    cup (x (b 0)) (x (b 1)) = 1 := by
  rw [firstCMScalePair e π hne b h0 h1 x cup alt, comp, normal]

#print axioms firstCMScalePairComp
end Q484.Crystal.NeroFirstCopy
