import Q484.AddChange.Pivot

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra MvPolynomial.weightedGradedAlgebra
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {K F I : Type} [Field K] [Field F] [Algebra K F]
    {A : AbelianVariety K} (e : A.variety.left ⟶ space (Fin 3) K) (A₀ : Fin 5 → K)

/-- The pullback of the long cubic in the standard chart Z ≠ 0 vanishes. -/
def VectorAffineModel : Prop :=
  let x := e.app (U K 2) (sectionEquiv K 2 (ratio K 2 0))
  let y := e.app (U K 2) (sectionEquiv K 2 (ratio K 2 1))
  let c := fun j => algebraMap K Γ(A.variety.left, e ⁻¹ᵁ U K 2) (A₀ j)
  y^2 + c 0*x*y + c 2*y = x^3 + c 1*x^2 + c 3*x + c 4

theorem vectorAffine (hcurve : VectorAffineModel e A₀) (Y : I → A.pointsOver F)
    (hy : ∀ t, (Y t).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2) :
    let x := fun t => pivotRatios e 2 (Y t) (hy t)
    let c := fun i => algebraMap K F (A₀ i)
    let X := fun t => x t 0
    let Z := fun t => x t 1
    (∀ t, Z t^2 + c 0*X t*Z t + c 2*Z t = X t^3 + c 1*X t^2 + c 3*X t + c 4) ∧
    (∀ t h, x t h = X t ∨ x t h = Z t ∨ x t h = 1) := by
  intro x c X Z
  constructor
  · intro t
    unfold VectorAffineModel at hcurve
    have he := congrArg (ambientEval (e ⁻¹ᵁ U K 2) (Y t).toMul (hy t)) hcurve
    simp only [map_add, map_mul, map_pow, AlgHom.commutes] at he
    exact he
  · intro t h
    fin_cases h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · right
      right
      change pivotRatios e 2 (Y t) (hy t) 2 = 1
      unfold pivotRatios
      rw [ratio_diag, map_one, map_one, map_one]

#print axioms vectorAffine
end Q484.HeightFull
