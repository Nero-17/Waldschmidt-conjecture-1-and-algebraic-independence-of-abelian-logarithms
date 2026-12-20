import Q484.HeightFull.N6SameUnitEnd
import Q484.HeightFull.N6OriginAnyRigid
import Q484.HeightFull.N6DenseAtlasSupply
import Q484.HeightFull.ActualBostCubicDenseSupply
import Q484.HeightFull.ActualOriginCoordinateSupply
import Q484.HeightFull.ActualBostPicBridge
import Q484.HeightFull.N6OriginRepresentative
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
open Q484.Geometry ActualVectorAtlas Q484.Crystal Q484.AddChange Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option quotPrecheck false
section
open Q484.Height Q484.Height.IntegralTorus Q484.Height.MarkedProjection Q484.Main Q484.Curve
open scoped CategoryTheory.Obj Classical
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (g₂ g₃ : K) [(markedShort g₂ g₃).IsElliptic]
local notation "WC" => (((markedShort g₂ g₃).baseChange K).baseChange ℂ).toProjective
local notation "ShortX" => (vectorCubic (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)
local notation "ShortEmb" => (vectorCubicEmbedding (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)

def N6DenseShortSource : Prop :=
  ∀ [GrpObj ShortX] [IsCommMonObj ShortX] [Smooth (ShortX).hom] [GeometricallyConnected (ShortX).hom],
    let A := vectorCubicAbelianClassical (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆ (vectorCubicConnected _ _)
    let e : A.variety.left ⟶ space (Fin 3) K := ShortEmb
    letI : IsClosedImmersion e := (vectorCubicClosed _ _).1
    ((1 : Over.mk (𝟙 (Spec (.of K))) ⟶ ShortX).left ≫ ShortEmb) (⊥ : PrimeSpectrum K) ∉ U K (2 : Fin 3) →

    N6DenseAtlasLaw (A:=A) e (markedShort g₂ g₃) ∧
    ∀ E : VectorExtension A, E.degree = 1 → actualBostLineComparison E (AlgebraicClosure K)

theorem n6DenseShortOrigin (plane : N6MilnePlaneSource g₂ g₃)
    (source : N6DenseShortSource g₂ g₃) : ActualBostOriginAtlas g₂ g₃ := by
  apply n6DenseAtlasSupply
  intro grp comm sm conn A e org
  letI : IsClosedImmersion e := (vectorCubicClosed _ _).1
  refine ⟨n6OriginAnyRigid (A:=A) g₂ g₃ e (vectorCubicClosed _ _).2.1
    (vectorCubicClosed _ _).2.2.1 plane ?_ (algebraMap K ℂ), @source grp comm sm conn org⟩
  intro jin ho
  obtain ⟨_,_,_,_,k,_,_,hk⟩ := actionCubicJin jin
  let i : A.variety ≅ jin.X := k.symm
  have hi : i.hom.left ≫ jin.i = e := by
    rw [← hk,← Category.assoc]
    change (k.inv ≫ k.hom).left ≫ ShortEmb = ShortEmb
    rw [k.inv_hom_id]
    exact Category.id_comp _
  exact ⟨i,hi,n6SameUnitEnd (A:=A) g₂ g₃ e (vectorCubicClosed _ _).2.1
    (vectorCubicClosed _ _).2.2.1 org jin ho i hi⟩

#print axioms n6DenseShortOrigin
end
end Q484.HeightFull

