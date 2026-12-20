import Q484.Curve.ProjectiveCoordinates
import Q484.Curve.ExtendedEnd
import Q484.Rank.PowerBaseMul

namespace Q484.Unnumbered
open WeierstrassCurve.Projective Q484.Geometry Q484.Curve Q484.Rank
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
local notation "Ω" => AlgebraicClosure ℚ
variable [DecidableEq Ω] (E : AbelianVariety ℚ) (c : CubicRepresentatives E)
    (x : (powerBaseObject E).points)

theorem omega_point_value :
    Point.toAffine (descentProjective Ω) (c.rep Ω ((extendedPoints E).symm x)).val =
      c.coordinates.t Ω ((extendedPoints E).symm x) := rfl

theorem omega_point_z_ne_zero :
    (c.rep Ω ((extendedPoints E).symm x)).val 2 ≠ 0 ↔ x ≠ 0 := by
  constructor
  · intro hz hx
    have h := omega_point_value E c x
    have hp := (ellipticTriple_iff (descentProjective Ω) _).mpr
      (c.rep Ω ((extendedPoints E).symm x)).property
    have he : c.coordinates.t Ω ((extendedPoints E).symm x) = 0 := by
      exact (congrArg (fun z => c.coordinates.t Ω ((extendedPoints E).symm z)) hx).trans
        ((congrArg (c.coordinates.t Ω) (map_zero (extendedPoints E).symm)).trans
          (map_zero (c.coordinates.t Ω)))
    rw [he, Point.toAffine_of_Z_ne_zero hp hz] at h
    contradiction
  · intro hx hz
    have h := omega_point_value E c x
    rw [Point.toAffine_of_Z_eq_zero hz] at h
    apply hx
    apply (extendedPoints E).symm.injective
    apply (c.coordinates.t Ω).injective
    exact h.symm.trans ((congrArg (c.coordinates.t Ω) (map_zero (extendedPoints E).symm)).trans
      (map_zero (c.coordinates.t Ω))).symm

#print axioms omega_point_z_ne_zero
end Q484.Unnumbered


