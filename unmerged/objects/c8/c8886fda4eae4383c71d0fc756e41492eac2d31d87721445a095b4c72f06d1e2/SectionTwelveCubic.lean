import Q484.Curve.ProjectiveCoordinates
import Q484.Rank.CounterModel

namespace Q484.Curve
open Q484.Geometry Q484.Rank WeierstrassCurve WeierstrassCurve.Projective CategoryTheory
open scoped CategoryTheory.MonObj
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
variable [DecidableEq Ω]

private theorem cubicCM_some {x y u v : Ω} (h : (descentCurve Ω).Nonsingular x y)
    (k : (descentCurve Ω).Nonsingular u v) (hx : u = -x) (hy : v = algebraicI * y) :
    ellipticCM algebraicI algebraicI_sq (.some x y h) = .some u v k := by
  subst u v
  rfl

theorem cubicCM_triple (P Q : ellipticTriple (descentProjective Ω))
    (eq : Q.val ≈ ![-P.val 0, algebraicI * P.val 1, P.val 2]) :
    ellipticCM algebraicI algebraicI_sq (tripleToAffine (descentProjective Ω) P) =
      tripleToAffine (descentProjective Ω) Q := by
  have hp := (ellipticTriple_iff (descentProjective Ω) P.val).mpr P.property
  have hq := (ellipticTriple_iff (descentProjective Ω) Q.val).mpr Q.property
  let R : Fin 3 → Ω := ![-P.val 0, algebraicI * P.val 1, P.val 2]
  have hr : (descentProjective Ω).Nonsingular R := by
    obtain ⟨u,hu⟩ := eq
    rw [← hu] at hq
    exact (nonsingular_smul _ u.isUnit).mp hq
  change ellipticCM algebraicI algebraicI_sq (Point.toAffine (descentProjective Ω) P.val) =
    Point.toAffine (descentProjective Ω) Q.val
  rw [Point.toAffine_of_equiv eq]
  by_cases hz : P.val 2 = 0
  · have h : R 2 = 0 := hz
    rw [Point.toAffine_of_Z_eq_zero hz, Point.toAffine_of_Z_eq_zero h, map_zero]
  · have h : R 2 ≠ 0 := hz
    rw [Point.toAffine_of_Z_ne_zero hp hz, Point.toAffine_of_Z_ne_zero hr h]
    apply cubicCM_some
    · exact neg_div _ _
    · exact mul_div_assoc _ _ _

/-- The coordinate change of Milne EC II.2.1, with c = -i. -/
theorem cubicCM_geometric (E : AbelianVariety ℚ) (c : CubicRepresentatives E)
    (g : ambientBase E.variety Ω ⟶ ambientBase E.variety Ω) [IsMonHom g]
    (changeCoords : ∀ x : schemePoints (ambientBase E.variety Ω) (fieldSource Ω),
      let P := c.rep Ω ((extendedPoints E).symm x)
      let Q := c.rep Ω ((extendedPoints E).symm (Additive.ofMul (x.toMul ≫ g)))
      Q.val ≈ ![-P.val 0, algebraicI * P.val 1, P.val 2]) :
    ellipticCM algebraicI algebraicI_sq ∈ geometricEllipticEnd E (c.coordinates.t Ω) := by
  exact ⟨g, inferInstance, fun x => cubicCM_triple _ _ (changeCoords x)⟩

#print axioms cubicCM_geometric
end
end Q484.Curve
