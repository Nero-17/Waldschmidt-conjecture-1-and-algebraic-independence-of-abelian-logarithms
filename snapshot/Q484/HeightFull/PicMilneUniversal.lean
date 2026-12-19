import Q484.HeightFull.PicMilneCurve
import Q484.HeightFull.PicIdealBostUniversal

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Curve Q484.Main Q484.JointCrystal
open Q484.Projection.ProjectiveChart Q484.Local Q484.AddSection Q484.AddChange Q484.HeightGrid Q484.Height
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj Classical
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] ActionJinModel.group ActionJinModel.comm ActionJinModel.smooth
  ActionJinModel.integral ActionJinModel.closed
variable {K : Type} [Field K] [NumberField K] (g₂ g₃ : K)
variable [(markedShort g₂ g₃).IsElliptic]
local notation "WC" => (((markedShort g₂ g₃).baseChange K).baseChange ℂ).toProjective

/-- Bost §2.3.5, on curves isomorphic as groups to the smooth plane model.
The dimension of the kernel is the dimension of the dual curve. -/
def PicBostCurve : Prop :=
  ∀ (jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)
    (B : AbelianVariety K) (e : jin.X ≅ B.variety),
    IsMonHom e.hom → IsMonHom e.inv →
    ∃ E : VectorExtension B, E.universal ∧ E.degree = 1

theorem picMilneUniversal (plane : PicMilnePlane g₂ g₃) (bost : PicBostCurve g₂ g₃) :
    ∃ jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆,
      ActionJinClassification jin ∧ ActionArchLaw g₂ g₃ jin := by
  obtain ⟨jin,_,formula⟩ := plane
  refine ⟨jin, ?_, ?_⟩
  · intro B e he hi
    obtain ⟨E,hE,hd⟩ := bost jin B e he hi
    exact picIdealBostUniversal E hE hd
  intro σ
  letI := σ.toAlgebra
  letI := vectorArchShortElliptic g₂ g₃ σ
  change ActionArchJinLaw jin WC
  intro x y P Q R hp hq hr
  have h₁ : (WC).a₁ = 0 := by simp [markedShort,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  have h₂ : (WC).a₂ = 0 := by simp [markedShort,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  have h₃ : (WC).a₃ = 0 := by simp [markedShort,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  exact vectorCubicLawPoint WC h₁ h₂ h₃ P Q R (formula σ x.toMul y.toMul P Q R hp hq hr)

#print axioms picMilneUniversal
end Q484.HeightFull
