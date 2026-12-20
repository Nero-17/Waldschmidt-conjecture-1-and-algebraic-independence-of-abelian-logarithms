import Q484.Curve.ProjectiveCoordinates

namespace Q484.Unnumbered
open Q484.Geometry Q484.Curve
open scoped CategoryTheory.MonObj

variable {E : AbelianVariety ℚ} (c : CubicRepresentatives E)
  {K L : Type} [Field K] [CharZero K] [DecidableEq K]
  [Field L] [CharZero L] [DecidableEq L]

theorem inverse_rep_natural (φ : K →+* L) (P : (descentCurve K).Point) :
    restrictPoints E.variety (ellipticFieldArrow φ) ((c.coordinates.t K).symm P) =
      (c.coordinates.t L).symm (descentPointMap φ P) := by
  apply (c.coordinates.t L).injective
  rw [← c.coordinates.natural φ, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

theorem inverse_rep_sum (φ : K →+* L) (P Q : (descentCurve K).Point) :
    restrictPoints E.variety (ellipticFieldArrow φ) ((c.coordinates.t K).symm (P + Q)) =
      (c.coordinates.t L).symm (descentPointMap φ P) +
      (c.coordinates.t L).symm (descentPointMap φ Q) := by
  rw [inverse_rep_natural c φ, map_add, map_add]

#print axioms inverse_rep_natural
#print axioms inverse_rep_sum
end Q484.Unnumbered
