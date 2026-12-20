import Q484.Curve.ProjectiveCoordinates
import Q484.Curve.ExtendedEnd
import Q484.Rank.PowerBaseMul

namespace Q484.Unnumbered
open Q484.Geometry Q484.Curve Q484.Rank
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
local notation "Ω" => AlgebraicClosure ℚ

theorem omega_nonzero (E : AbelianVariety ℚ) (c : CubicRepresentatives E) :
    ∃ x : (powerBaseObject E).points, x ≠ 0 := by
  let P : (descentCurve Ω).Point :=
    .mk ((descentCurveEquation 0 0).mpr (by norm_num))
  have hp : P ≠ 0 := by
    intro h
    let flag : (descentCurve Ω).Point → Bool
      | .zero => false
      | .some _ _ _ => true
    have he : true = false := congrArg flag h
    cases he
  let e := (c.coordinates.t Ω).symm.trans (extendedPoints E)
  refine ⟨e P, ?_⟩
  intro h
  exact hp (e.injective (h.trans (map_zero e).symm))

#print axioms omega_nonzero
end Q484.Unnumbered

