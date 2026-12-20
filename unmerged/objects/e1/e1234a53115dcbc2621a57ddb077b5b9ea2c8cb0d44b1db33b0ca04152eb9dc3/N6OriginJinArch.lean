import Q484.HeightFull.N6OriginJinRep
import Q484.HeightFull.N6MilnePlaneSource
import Q484.HeightFull.ActualBostPicBridge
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

theorem n6OriginJinArch (source : N6MilnePlaneSource g₂ g₃) :
    ∃ jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆,
      ActionJinOrigin jin ∧ ActionArchLaw g₂ g₃ jin ∧
      ∀ {A : AbelianVariety K} (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e],
        e ≫ projection (Fin 3) K = A.variety.hom →
        Set.range e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆) →
        ∀ (i : jin.X ≅ A.variety) [IsMonHom i.inv], i.hom.left ≫ e = jin.i →
        ∀ σ : K →+* ℂ, letI := σ.toAlgebra
        N6OriginRepresentative (A:=A) e := by
  obtain ⟨jin,origin,formula⟩ := n6MilnePlaneSource g₂ g₃ source
  have law : ActionArchLaw g₂ g₃ jin := by
    intro σ
    letI := σ.toAlgebra
    letI := vectorArchShortElliptic g₂ g₃ σ
    change ActionArchJinLaw jin WC
    intro x y P Q R hp hq hr
    have h₁ : (WC).a₁ = 0 := by simp [markedShort,WeierstrassCurve.baseChange,WeierstrassCurve.map]
    have h₂ : (WC).a₂ = 0 := by simp [markedShort,WeierstrassCurve.baseChange,WeierstrassCurve.map]
    have h₃ : (WC).a₃ = 0 := by simp [markedShort,WeierstrassCurve.baseChange,WeierstrassCurve.map]
    exact vectorCubicLawPoint WC h₁ h₂ h₃ P Q R (formula σ x.toMul y.toMul P Q R hp hq hr)
  refine ⟨jin,origin,law,?_⟩
  intro A e _ he image i _ hi σ
  exact n6OriginJinRep (A:=A) g₂ g₃ e he image jin i hi law σ

#print axioms n6OriginJinArch
end Q484.HeightFull

