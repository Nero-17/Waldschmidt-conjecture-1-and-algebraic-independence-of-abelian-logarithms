import Q484.Unnumbered.CubicYN6
import Q484.Unnumbered.ParameterAffineN6
namespace Q484.Unnumbered
open Q484.Geometry Q484.Rank Q484.Curve CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
set_option maxHeartbeats 2400000

attribute [local instance] sectionAlgebra Lie.localAlgebra
variable [DecidableEq Ω] (E : AbelianVariety ℚ) (c : CubicRepresentatives E)


theorem cubic_y_affine_positive
    (U : (powerBaseObject E).variety.left.Opens) (hu : pointSupport (powerBaseObject E).variety (powerBaseObject E).origin ∈ U)
    (t w : Γ((powerBaseObject E).variety.left,U))
    (dim : Module.finrank Ω (lieSpace (powerBaseObject E).variety (powerBaseObject E).origin) = 1)
    (val : ∀ (x : (powerBaseObject E).points) (hx : pointSupport (powerBaseObject E).variety x.toMul ∈ U),
      let P := c.rep Ω ((extendedPoints E).symm x)
      sectionValue U t x.toMul.left hx = -P.val 0 / P.val 1)
    (curve : w = t ^ 3 - t * w ^ 2)
    (aff : IsAffineOpen U)
    (alg : Function.Surjective (MvPolynomial.aeval (R := Ω) ![t,w]))
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [Algebra Ω L] [NormedAlgebra ℚ_[p] L] :
    let C := cubicYChart (powerBaseObject E) U hu t
    (powerBaseObject E).goodParameters C ∧ ∃ log : (powerBaseObject E).points →+ (Fin 1 → L), (powerBaseObject E).normalizedLog p C log ∧
      ∀ (r : Ω) (hr : r^2 = 5),
        let x := counterTwist r hr counterP
        let e := (c.coordinates.t Ω).symm.trans (extendedPoints E)
        log (e (ellipticCM algebraicI algebraicI_sq x)) 0 =
          algebraMap Ω L algebraicI * log (e x) 0 := by
  have ht : sectionValue U t (powerBaseObject E).origin.left hu = 0 := by
    have h := (val 0 hu).trans (c.parameter ((extendedPoints E).symm 0)).symm
    rw [map_zero, map_zero] at h
    exact h
  have hw : sectionValue U w (powerBaseObject E).origin.left hu = 0 := by
    rw [curve]
    unfold sectionValue at *
    simp only [map_sub, map_pow, map_mul, ht, zero_pow (by decide : 3 ≠ 0), zero_mul, sub_zero]
  exact cubic_y_positive E c U hu t w dim val curve
    (parameter_affine _ _ U hu aff t w ht hw alg) p L

#print axioms cubic_y_affine_positive
end
end Q484.Unnumbered
