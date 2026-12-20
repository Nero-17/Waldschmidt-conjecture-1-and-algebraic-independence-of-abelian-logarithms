import Q484.HeightFull.N7SelectedAtlas
import Q484.HeightFull.ActualPolarPeriodFactorN7
import Q484.HeightFull.ActualBostSelectedDimN7
import Q484.HeightFull.ActualBostPlaneDimensionN7
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Curve Q484.Height
open Q484.AddChange Q484.AddGraph Q484.Projection.ProjectiveChart WeierstrassCurve.Projective
open Q484.JointCrystal Q484.Local Q484.AddSection
open scoped CategoryTheory.MonObj Classical
attribute [local instance] ActionJinModel.group ActionJinModel.comm
set_option maxHeartbeats 7000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
variable {K : Type} [Field K] [NumberField K] (g₂ g₃ : K) [(markedShort g₂ g₃).IsElliptic]
open scoped CategoryTheory.Obj
open Q484.HeightFull.MarkedArchClassical
open Q484.Height.MarkedProjection Q484.HeightGrid Q484.HeightGrid.Direct
set_option synthInstance.maxSize 8192
local notation "ShortX" => (vectorCubic (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)
local notation "ShortEmb" => (vectorCubicEmbedding (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)

open ActualVectorAtlas
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 250000
theorem n7SelectedPeriodReal
    (jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)
    (law : ActionArchLaw g₂ g₃ jin) (lattice : entry75LatticeExistence)
    (uniform : entry75ShortUniformization) (sigma : ActionArchSigma) :
    ∃ (A : AbelianVariety K) (i : jin.X ≅ A.variety),
      IsMonHom i.hom ∧ IsMonHom i.inv ∧
      Module.finrank K (lieSpace A.variety A.origin) = 1 ∧
      ∀ [IrreducibleSpace A.variety.left]
    (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] [Algebra.IsAlgebraic K L]
    (src : VectorExtension (actualBostGeomBaseN7 A L)) (hs : src.degree = 1)
    (q : ∀ F : VectorExtension A, ActualBostGeometricArrowN7 src F)
    (unique : ∀ F (g : ActualBostGeometricArrowN7 src F), g = q F), ∃ E : VectorExtension A, E.degree = 1 ∧ E.universal := by
  let τ : K →+* ℂ := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toRingHom
  letI := τ.toAlgebra
  obtain ⟨g,c,s,h,i,ih,ii,hi⟩ := actionCubicJin jin
  let A := vectorCubicAbelianClassical (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆ (vectorCubicConnected _ _)
  let e : A.variety.left ⟶ space (Fin 3) K := ShortEmb
  have dim := actualBostJinDimensionN7 g₂ g₃ jin law τ i ih ii hi
  refine ⟨A,i,ih,ii,dim,?_⟩
  intro irr L fld alg acl aa src hs q unique
  letI : IsClosedImmersion e := (vectorCubicClosed _ _).1
  have image : Set.range e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆) :=
    (vectorCubicClosed _ _).2.2.1
  have he : e ≫ projection (Fin 3) K = A.variety.hom := (vectorCubicClosed _ _).2.1
  letI := vectorArchShortElliptic g₂ g₃ τ
  obtain ⟨data,_⟩ := actionArchInput g₂ g₃ jin law lattice uniform sigma i ih ii hi τ
  obtain ⟨hb,ell,u,rep⟩ := actualPolarJinInputN7 g₂ g₃ (A:=A) e he image jin i hi law τ
  have hfour : (markedShort (τ g₂) (τ g₃)).a₄ = algebraMap K ℂ (markedShort g₂ g₃).a₄ := by
    simp [markedShort, RingHom.algebraMap_toAlgebra, map_ofNat]
  exact actualPolarPeriodFactorN7 (curve:=A) (g₂:=τ g₂) (g₃:=τ g₃) e (markedShort g₂ g₃).a₆
    u rep hb he (markedShort g₂ g₃).a₄ image (markedShort g₂ g₃) rfl rfl rfl rfl rfl
    data hfour L src hs q unique
#print axioms n7SelectedPeriodReal
end Q484.HeightFull

