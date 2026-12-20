import Q484.HeightFull.PicMilneCurve
import Q484.HeightFull.VectorPlaneOneToOne
import Q484.HeightFull.VectorCubicValue
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.AddGraph Q484.Main
open Q484.Projection.ProjectiveChart Q484.Height Q484.Curve
open scoped CategoryTheory.MonObj Classical
attribute [local instance] ActionJinModel.group ActionJinModel.comm ActionJinModel.closed ActionJinModel.integral
set_option maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency true
variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}

theorem n6SameUnitIso (g₂ g₃ : K)
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆))
    (jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)
    : ∃ i : A.variety ≅ jin.X, i.hom.left ≫ jin.i = e := by
  haveI : AlgebraicGeometry.IsReduced A.variety.left := by
    obtain ⟨h⟩ := (inferInstance : GeometricallyReduced A.variety.hom)
    exact h (𝟙 (Spec (.of K))) (𝟙 A.variety.left) A.variety.hom (IsPullback.of_horiz_isIso ⟨by simp⟩)
  obtain ⟨j,hj⟩ := actionCubicIso (X:=A.variety) _ _ e he image
  haveI : AlgebraicGeometry.IsReduced jin.X.left := by
    obtain ⟨h⟩ := (inferInstance : GeometricallyReduced jin.X.hom)
    exact h (𝟙 (Spec (.of K))) (𝟙 jin.X.left) jin.X.hom (IsPullback.of_horiz_isIso ⟨by simp⟩)
  obtain ⟨k,hk⟩ := actionCubicIso (X:=jin.X) _ _ jin.i jin.overEq jin.support
  refine ⟨j ≪≫ k.symm,?_⟩
  have h : (j.hom ≫ k.inv) ≫ k.hom = j.hom := by rw [Category.assoc,k.inv_hom_id,Category.comp_id]
  rw [← hk,← Category.assoc]
  exact (congrArg (fun f => f.left ≫ vectorCubicEmbedding (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆) h).trans hj
#print axioms n6SameUnitIso
end Q484.HeightFull
