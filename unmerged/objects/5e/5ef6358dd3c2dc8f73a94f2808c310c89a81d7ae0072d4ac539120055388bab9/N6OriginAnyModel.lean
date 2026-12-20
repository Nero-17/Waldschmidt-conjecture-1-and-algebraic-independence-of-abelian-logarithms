import Q484.HeightFull.N6OriginAnyRigid
import Q484.HeightFull.N6SameUnit
namespace Q484.HeightFull
open Q484.Main Q484.Curve Q484.AddGraph Q484.AddChange Q484.Local
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Height Q484.Projection.ProjectiveChart
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj Classical
attribute [local instance] ActionJinModel.group ActionJinModel.comm
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
theorem n6OriginAnyModel {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {A : AbelianVariety K}
    (g₂ g₃ : K) [(markedShort g₂ g₃).IsElliptic]
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆))
    (source : N6MilnePlaneSource g₂ g₃)
    (org : ((1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety).left ≫ e) (⊥ : PrimeSpectrum K) ∉ U K (2 : Fin 3)) :
    N6OriginRepresentative (A:=A) e := by
  exact n6OriginAnyRigid (A:=A) g₂ g₃ e he image source
    (n6SameUnit (A:=A) g₂ g₃ e he image org) (algebraMap K ℂ)
#print axioms n6OriginAnyModel
end Q484.HeightFull
