import Q484.HeightFull.ActionArchCases
import Q484.HeightFull.ActionArchSilverman
import Q484.HeightFull.N7AtlasLocalOrigin

namespace Q484.HeightFull
open Q484.JointCrystal Q484.Curve Q484.Main Q484.HeightGrid Q484.Height
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 250000
set_option quotPrecheck false
attribute [local instance] ActionJinModel.group ActionJinModel.comm
variable {K : Type} [Field K] [NumberField K] (g₂ g₃ : K)
local notation "WC" => (((markedShort g₂ g₃).baseChange K).baseChange ℂ).toProjective

theorem n7MilnePlaneActual [(markedShort g₂ g₃).IsElliptic]
    (jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)
    (silverman : ActionSilverman g₂ g₃ jin) (rigid : ActionSquareRigidity jin.X) :
    N6MilnePlaneSource g₂ g₃ := by
  obtain ⟨op,left,right,law⟩ := silverman
  refine ⟨jin,?_⟩
  intro σ
  letI := σ.toAlgebra
  letI := vectorArchShortElliptic g₂ g₃ σ
  intro x y P Q R hp hq hr
  obtain ⟨P',Q',R',hp',hq',hr',cases⟩ := law σ x y
  rw [actionArchAxes op left right rigid _ x y] at hr'
  have h₁ : (WC).a₁ = 0 := by simp [markedShort,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  have h₂ : (WC).a₂ = 0 := by simp [markedShort,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  have h₃ : (WC).a₃ = 0 := by simp [markedShort,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  apply actionArchCases WC h₁ h₂ h₃ P Q R
  rw [actionArchRepresentative WC P P' _ hp hp', actionArchRepresentative WC Q Q' _ hq hq',
    actionArchRepresentative WC R R' _ hr hr']
  exact vectorCubicLawPoint WC h₁ h₂ h₃ P' Q' R' cases

theorem n7MilnePlaneActualOrigin [Algebra K ℂ]
    (data : ∀ ell : (markedShort g₂ g₃).IsElliptic, letI := ell
      ∃ jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆,
        ActionSilverman g₂ g₃ jin ∧ ActionSquareRigidity jin.X ∧ N7AtlasLocalData g₂ g₃) :
    N6RawSameOrigin g₂ g₃ := by
  apply n7AtlasLocalOrigin
  intro ell
  letI := ell
  obtain ⟨jin,law,rigid,atlas⟩ := data ell
  exact ⟨n7MilnePlaneActual g₂ g₃ jin law rigid,atlas⟩

#print axioms n7MilnePlaneActual
#print axioms n7MilnePlaneActualOrigin
end Q484.HeightFull

