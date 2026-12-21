import Q484.Crystal.ExceptionNeroFirstCMShiftCurveN7
namespace Q484.Crystal.NeroFirstCopy
theorem firstCMCurveDeltaN7 {R : Type} [CommRing R] (ζ : R)
    (hz : ζ^2 + ζ + 1 = 0) : (firstCMCurve ζ).Δ = 16 := by
  have h₃ : ζ^3 = 1 := by linear_combination (ζ-1)*hz
  have h : 1 + ζ^2 = -ζ := by linear_combination hz
  calc
    (firstCMCurve ζ).Δ = 16 * ζ^4 * (1 + ζ^2)^2 := by
      simp only [firstCMCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    _ = 16 * (ζ^3)^2 := by rw [h]; ring
    _ = 16 := by rw [h₃, one_pow, mul_one]

theorem firstCMCurveEllipticN7 {R : Type} [Field R] [CharZero R] (ζ : R)
    (hz : ζ^2 + ζ + 1 = 0) : (firstCMCurve ζ).IsElliptic := by
  constructor
  rw [firstCMCurveDeltaN7 ζ hz]
  exact isUnit_iff_ne_zero.mpr (by norm_num)
#print axioms firstCMCurveEllipticN7
end Q484.Crystal.NeroFirstCopy