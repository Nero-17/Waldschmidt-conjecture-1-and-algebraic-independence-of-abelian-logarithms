import Q484.Unnumbered.OmegaRepN6

namespace Q484.Unnumbered
open WeierstrassCurve.Projective Q484.Geometry Q484.Curve Q484.Rank
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
local notation "Ω" => AlgebraicClosure ℚ

theorem omega_finite (E : AbelianVariety ℚ) (c : CubicRepresentatives E)
    {L : Type} [Field L] [CharZero L] [Algebra Ω L]
    (y : (powerBaseObject E).pointsOver L)
    (h : ∀ x : (powerBaseObject E).points,
      ¬ (c.rep L (omegaForget E y)).val ≈
        (c.rep L (omegaForget E ((powerBaseObject E).extend L x))).val) :
    (c.rep L (omegaForget E y)).val 2 ≠ 0 := by
  intro hz
  apply h 0
  rw [map_zero, map_zero]
  apply (tripleToAffine_eq_iff _ _ _).mp
  change Point.toAffine (descentProjective L) (c.rep L (omegaForget E y)).val =
    c.coordinates.t L 0
  rw [Point.toAffine_of_Z_eq_zero hz, map_zero]

#print axioms omega_finite
end Q484.Unnumbered
