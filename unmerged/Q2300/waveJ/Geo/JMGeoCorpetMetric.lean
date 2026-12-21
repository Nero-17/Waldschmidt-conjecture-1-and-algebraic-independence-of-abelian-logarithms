import JKGeoCorpet
import Q484.Main.Corpet

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.Main
set_option backward.isDefEq.respectTransparency false

/-- Q484_Heights_Frobenius.tex, line 895, maximal-coordinate chart.
Uses Q484/Main/Corpet.lean, reductionDistance_eq (lines 32–35). -/
theorem corpet_reductionDistance_eq_integral_chart
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L]
    [NormedAlgebra ℚ_[p] L] {K I : Type} [Field K] [Algebra K L] [Fintype I]
    {A : AbelianVariety K} (f : A.variety.left ⟶ space I K)
    (P : A.pointsOver L) (x : I → L) (hx : Normalized (P.toMul.left ≫ f) x)
    (i j : I) (hj : inChart (P.toMul.left ≫ f) j)
    (integral : ∀ k, ‖affineCoord (P.toMul.left ≫ f) j hj k‖ ≤ 1) :
    reductionDistance p L (x i) (hx.bound i) =
      ‖affineCoord (P.toMul.left ≫ f) j hj i‖ := by
  rw [reductionDistance_eq]
  refine (corpet_integral_chart_norm x (affineCoord (P.toMul.left ≫ f) j hj)
    j hx.unit (hx.bound j) integral ?_).2 i
  intro k
  simpa only [mul_comm] using hx.chart j hj k

#print axioms corpet_reductionDistance_eq_integral_chart
end Q484.Main
