import Q484.Crystal.ExceptionNeroFirstCechTwoForms

namespace Q484.Crystal.NeroFirstCopy

variable {R : Type} [Field R] [CharZero R]
    (W : WeierstrassCurve.Affine R) [W.IsElliptic]

theorem specialN7Omega23 :
    (traceTransportBasis W).vector (1,0) = (traceTransportBasis W).ω := by
  change (1 : R) • (traceTransportBasis W).ω + (0 : R) • (traceTransportBasis W).η = _
  rw [one_smul, zero_smul, add_zero]

theorem specialN7OmegaClass23 {E : Type} [AddCommGroup E] [Module R E]
    (read : LinearMap.ker (kahlerTotalNext R W.CoordinateRing
      (pdInfinityRing W) (pdAffineIntersection W)) →ₗ[R] E)
    (coordinates : (R × R) ≃ₗ[R] E)
    (realize : ∀ p, read ((traceTransportBasis W).vector p) = coordinates p) :
    read ((1 : R) • (traceTransportBasis W).ω) = coordinates (1,0) := by
  simpa only [one_smul, specialN7Omega23 W] using realize (1,0)

#print axioms specialN7OmegaClass23
end Q484.Crystal.NeroFirstCopy
