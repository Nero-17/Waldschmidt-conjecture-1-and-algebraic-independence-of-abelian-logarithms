import Q484.HeightFull.VectorAffine

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra MvPolynomial.weightedGradedAlgebra
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) (W : WeierstrassCurve K)

/-- The projective cubic vanishes on the image in each standard trivialization. -/
def VectorCubic : Prop :=
  ∀ i : Fin 3,
    (W.map (algebraMap K Γ(A.variety.left, e ⁻¹ᵁ U K i))).toProjective.Equation
      (fun j => e.app (U K i) (sectionEquiv K i (ratio K i j)))

theorem vectorAffineCubic (h : VectorCubic e W) :
    VectorAffineModel e ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆] := by
  have he := (WeierstrassCurve.Projective.equation_iff _).mp (h 2)
  have hz : e.app (U K (2 : Fin 3)) (sectionEquiv K 2 (ratio K 2 2)) = 1 := by
    rw [ratio_diag, map_one, map_one]
  simp only [hz, one_pow, mul_one, one_mul] at he
  exact sub_eq_zero.mp he

#print axioms vectorAffineCubic
end Q484.HeightFull
