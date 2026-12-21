import JActualHeightGlueRatio
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open Q484.Height.SegreChart Q484.AddChange
namespace Q484.Projection.ProjectiveChart
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem actualBaseClosed {I : Type} (K : Type) [Field K] (i : I) :
    (U K i).ι ≫ projection I K = nativeSourceBase K i := by
  let e := Proj.basicOpenIsoSpec (grading I K) (X i) (degree_X K i) (by decide)
  have comp : e.hom ≫ Proj.awayι (grading I K) (X i) (degree_X K i) (by decide) =
      (U K i).ι := by
    change e.hom ≫ e.inv ≫ (U K i).ι = _
    rw [Iso.hom_inv_id_assoc]
  unfold projection nativeSourceBase
  rw [← comp, Category.assoc, ← Category.assoc
    (Proj.awayι (grading I K) (X i) (degree_X K i) (by decide)) (Proj.toSpecZero (grading I K)),
    Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

end Q484.Projection.ProjectiveChart
