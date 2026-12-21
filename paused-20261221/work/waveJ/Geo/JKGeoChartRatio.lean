import JKGeoCorpet

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.Main
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- Two integral charts of the same point give the same coordinate norms. -/
theorem corpet_affineCoord_norm_change
    {L : Type} [NontriviallyNormedField L]
    {K : Type} [Field K] [Algebra K L]
    {A : AbelianVariety K} {I : Type} [Fintype I]
    (f : A.variety.left ⟶ space I K) (P : A.pointsOver L)
    (x : I → L) (unit : ∃ k, x k = 1) (bound : ∀ k, ‖x k‖ ≤ 1)
    (chart : ∀ (j : I) (hj : inChart (P.toMul.left ≫ f) j) (k : I),
      x k = x j * affineCoord (P.toMul.left ≫ f) j hj k)
    (j r : I) (hj : inChart (P.toMul.left ≫ f) j)
    (hr : inChart (P.toMul.left ≫ f) r)
    (bj : ∀ k, ‖affineCoord (P.toMul.left ≫ f) j hj k‖ ≤ 1)
    (br : ∀ k, ‖affineCoord (P.toMul.left ≫ f) r hr k‖ ≤ 1) (i : I) :
    ‖affineCoord (P.toMul.left ≫ f) j hj i‖ =
      ‖affineCoord (P.toMul.left ≫ f) r hr i‖ := by
  exact ((corpet_integral_chart_norm x _ j unit (bound j) bj (chart j hj)).2 i).symm.trans
    ((corpet_integral_chart_norm x _ r unit (bound r) br (chart r hr)).2 i)

#print axioms corpet_affineCoord_norm_change
end Q484.Main
