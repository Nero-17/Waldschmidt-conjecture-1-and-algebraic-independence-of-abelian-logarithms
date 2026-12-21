import Q484.HeightFull.MarkedFieldModel
import Q484.HeightFull.MarkedUnitOrbitNatural
import Q484.Division.Lift
namespace Q484.HeightFull
open Q484.Height CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 1800000
variable {L F Ω : Type} [Field L] [Field F] [Algebra L F] [Field Ω] [CharZero Ω]
    {A : AbelianVariety L} {g₂ g₃ : L}

theorem markedLift_ground
    (φ₀ : A.points →+ (markedShort g₂ g₃).Point)
    (aff : A.pointsOver F →+ WeierstrassCurve.Affine.Point ((markedShort g₂ g₃).baseChange F))
    (i₀ : Function.Injective φ₀) (iF : Function.Injective aff)
    (hx : ∀ a, markedX (aff (restrictPoints A.variety (fieldPointArrow L F) a)) =
      algebraMap L F (markedX (φ₀ a)))
    (hy : ∀ a, markedY (aff (restrictPoints A.variety (fieldPointArrow L F) a)) =
      algebraMap L F (markedY (φ₀ a)))
    {W : WeierstrassCurve.Affine Ω} (l : L →+* Ω) (ml : ((markedShort g₂ g₃).map l).toAffine = W)
    (f : F →+* Ω) (mf : (((markedShort g₂ g₃).baseChange F).map f).toAffine = W)
    (tower : ∀ z, f (algebraMap L F z) = l z) (a : A.points) :
    abscissaLift f mf (aff (restrictPoints A.variety (fieldPointArrow L F) a)) =
      abscissaLift l ml (φ₀ a) := by
  refine markedLift_change l ml f mf tower _ _ ?_ (hx a) (hy a)
  simp only [map_eq_zero_iff _ iF,map_eq_zero_iff _ (fieldPoints_injective L F A.variety),
    map_eq_zero_iff _ i₀]

#print axioms markedLift_ground
end Q484.HeightFull
