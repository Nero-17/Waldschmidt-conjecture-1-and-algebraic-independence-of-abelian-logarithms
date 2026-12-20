import Q484.HeightFull.N6UnitEnds
import Q484.HeightFull.N6InfinityPivot
import Q484.HeightFull.PicMilneCurve
import Q484.HeightFull.VectorPlaneOneToOne
import Q484.HeightFull.VectorCubicValue
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.AddGraph Q484.Main
open Q484.Projection.ProjectiveChart Q484.Height Q484.Curve
open scoped CategoryTheory.MonObj Classical
attribute [local instance] ActionJinModel.group ActionJinModel.comm
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency true
variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}

theorem n6SameUnitEnd     (g₂ g₃ : K)
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆))
    (org : ((1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety).left ≫ e) (⊥ : PrimeSpectrum K) ∉ U K (2 : Fin 3))
    (jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)
    (ho : ActionJinOrigin jin)
    (i : A.variety ≅ jin.X) (hi : i.hom.left ≫ jin.i = e) :
    (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety) ≫ i.hom = 1 := by
  let σ : K →+* ℂ := (Classical.choice (inferInstance : Nonempty (NumberField.InfinitePlace K))).embedding
  letI := NormedField.induced K ℂ σ σ.injective
  let x : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety := 1
  let y : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety :=
    (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ jin.X) ≫ i.inv
  have hy : (y.left ≫ e) (⊥ : PrimeSpectrum K) ∉ U K (2 : Fin 3) := by
    rw [← hi,← Category.assoc]
    change ((y ≫ i.hom).left ≫ jin.i) _ ∉ _
    simp only [y,Category.assoc,Iso.inv_hom_id,Category.comp_id]
    exact ho
  have xy := n6UnitEndsEqual (A:=A) _ _ e he image x y org hy
  change x ≫ i.hom = _
  rw [xy]
  simp only [y,Category.assoc,Iso.inv_hom_id,Category.comp_id]
#print axioms n6SameUnitEnd
end Q484.HeightFull









