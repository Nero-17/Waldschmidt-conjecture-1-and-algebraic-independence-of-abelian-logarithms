import Q484.HeightFull.ActualPolarJinInputN7
import Q484.HeightFull.ActionBostSelect
import Q484.Rank.BostDimension

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Curve Q484.Height
open Q484.AddChange Q484.AddGraph Q484.Projection.ProjectiveChart
open Q484.JointCrystal Q484.Local Q484.AddSection Q484.HeightGrid Q484.Rank
open scoped CategoryTheory.MonObj Classical
attribute [local instance] ActionJinModel.group ActionJinModel.comm
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {K : Type} [Field K] [NumberField K] (g₂ g₃ : K) [(markedShort g₂ g₃).IsElliptic]
local notation "WC" => (((markedShort g₂ g₃).baseChange K).baseChange ℂ).toProjective
local notation "X₀" => vectorCubic (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆

theorem actualBostJinDimensionN7
    (jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)
    (law : ActionArchLaw g₂ g₃ jin)
    [GrpObj X₀] [IsCommMonObj X₀] [Smooth (X₀).hom] [GeometricallyConnected (X₀).hom]
    (σ : K →+* ℂ) :
    let A := vectorCubicAbelianClassical (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆ (vectorCubicConnected _ _)
    let e : A.variety.left ⟶ space (Fin 3) K := vectorCubicEmbedding (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆
    ∀ (i : jin.X ≅ A.variety), IsMonHom i.hom → IsMonHom i.inv →
      i.hom.left ≫ e = jin.i → Module.finrank K (lieSpace A.variety A.origin) = 1 := by
  intro A e i hi hinv hp
  letI := σ.toAlgebra
  letI := vectorArchShortElliptic g₂ g₃ σ
  have h₁ : (WC).a₁ = 0 := by simp [markedShort,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  have h₂ : (WC).a₂ = 0 := by simp [markedShort,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  have h₃ : (WC).a₃ = 0 := by simp [markedShort,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  have add := actionArchJinLaw (A:=A) jin e i hp WC (law σ)
  obtain ⟨_,_,build⟩ := actionCubicExtension (F:=K) (markedShort g₂ g₃) rfl rfl rfl
  exact (build (fun x y P Q R hx hy hr =>
    actionArchCases WC h₁ h₂ h₃ P Q R (add x y P Q R hx hy hr))).1

theorem actualBostPlaneDimensionN7 (plane : PicMilnePlane g₂ g₃) (σ : K →+* ℂ) :
    ∃ (_ : GrpObj X₀) (_ : IsCommMonObj X₀) (_ : Smooth (X₀).hom)
      (_ : GeometricallyConnected (X₀).hom),
    let A := vectorCubicAbelianClassical (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆ (vectorCubicConnected _ _)
    Module.finrank K (lieSpace A.variety A.origin) = 1 ∧
      (BostDimension A → ∀ U : VectorExtension A, U.universal → U.degree = 1) := by
  obtain ⟨jin,_,formula⟩ := plane
  obtain ⟨g,c,s,h,i,ih,ii,hi⟩ := actionCubicJin jin
  have dim := actualBostJinDimensionN7 g₂ g₃ jin
    (actualPolarJinLawN7 g₂ g₃ jin formula) σ i ih ii hi
  exact ⟨g,c,s,h,dim,fun classification U hu => (classification.degree U hu).trans dim⟩

#print axioms actualBostJinDimensionN7
#print axioms actualBostPlaneDimensionN7
end Q484.HeightFull
