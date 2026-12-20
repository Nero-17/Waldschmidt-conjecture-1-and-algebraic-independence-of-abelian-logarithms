import Q484.HeightFull.ActualBostSelectedBridge

namespace Q484.HeightFull
set_option quotPrecheck false
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Crystal Q484.Height Q484.HeightGrid.Direct Q484.HeightGrid Q484.JointCrystal
open Q484.Height.MarkedProjectionData Q484.Main Q484.Curve Q484.ExtensionsFull
open Q484.HeightComplex Q484.HeightFull.MarkedArchClassical Q484.Signed
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
attribute [local instance] ActionJinModel.group ActionJinModel.comm
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13500000
set_option maxRecDepth 12000

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (g₂ g₃ : K)
  [(markedShort g₂ g₃).IsElliptic]
local notation "WC" => (((markedShort g₂ g₃).baseChange K).baseChange ℂ).toProjective

theorem actualBostModelN7 (plane : PicMilnePlane g₂ g₃) :
    ∃ jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆,
      ActionJinOrigin jin ∧
      (∀ σ : K →+* ℂ, letI := σ.toAlgebra; letI := vectorArchShortElliptic g₂ g₃ σ
      ∀ x y : Over.mk (fieldSpecMap K ℂ) ⟶ jin.X,
        ∀ P Q R : ellipticTriple WC,
          Normalized (L := ℂ) (K := K) (I := Fin 3) (x.left ≫ jin.i) P.val →
          Normalized (L := ℂ) (K := K) (I := Fin 3) (y.left ≫ jin.i) Q.val →
          Normalized (L := ℂ) (K := K) (I := Fin 3) ((x*y).left ≫ jin.i) R.val →
          vectorCubicCases (WC).a₄ P.val Q.val R.val) ∧
      ∃ (A : AbelianVariety K) (i : jin.X ≅ A.variety),
        IsMonHom i.hom ∧ IsMonHom i.inv := by
  obtain ⟨jin,origin,formula⟩ := plane
  obtain ⟨g,c,s,h,i,ih,ii,_⟩ := actionCubicJin jin
  let A := vectorCubicAbelianClassical (markedShort g₂ g₃).a₄
    (markedShort g₂ g₃).a₆ (vectorCubicConnected _ _)
  exact ⟨jin,origin,formula,A,i,ih,ii⟩

#print axioms actualBostModelN7
end Q484.HeightFull

