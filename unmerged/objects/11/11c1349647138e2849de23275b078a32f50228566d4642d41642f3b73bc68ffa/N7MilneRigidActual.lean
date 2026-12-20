import Q484.HeightFull.ActionArchCases
import Q484.HeightFull.ActualRigidAxes
import Q484.HeightFull.ActionArchSilverman
import Q484.HeightFull.N7AtlasLocalOrigin

namespace Q484.HeightFull
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
open scoped CategoryTheory.Obj
open Q484.JointCrystal Q484.Curve Q484.Main Q484.HeightGrid Q484.Height
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 250000
set_option quotPrecheck false
attribute [local instance] ActionJinModel.group ActionJinModel.comm ActionJinModel.integral ActionJinModel.closed
variable {K : Type} [Field K] [NumberField K] (g₂ g₃ : K)
local notation "WC" => (((markedShort g₂ g₃).baseChange K).baseChange ℂ).toProjective

theorem n7MilneRigidActual [(markedShort g₂ g₃).IsElliptic]
    (jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)
    (silverman : ActionSilverman g₂ g₃ jin) :
    N6MilnePlaneSource g₂ g₃ := by
  letI := vectorPlaneProper K
  haveI : IsProper jin.X.hom := by
    rw [← jin.overEq]
    infer_instance
  obtain ⟨op,left,right,law⟩ := silverman
  let m := CartesianMonoidalCategory.fst jin.X jin.X * CartesianMonoidalCategory.snd jin.X jin.X
  have prod (S : Over (Spec (.of K))) (a b : S ⟶ jin.X) : lift a b ≫ m = a * b := by
    unfold m
    rw [MonObj.comp_mul, lift_fst, lift_snd]
  have delta (S : Over (Spec (.of K))) (a b : S ⟶ jin.X)
      (h : lift a b ≫ op = a * b) : lift a b ≫ (op / m) = 1 := by
    refine mul_right_cancel (show (lift a b ≫ (op / m)) * (lift a b ≫ m) = 1 * (lift a b ≫ m) from ?_)
    rw [← MonObj.comp_mul, div_mul_cancel, one_mul, prod, h]
  have eq : op = m := div_eq_one.mp (actualRigidAxes (op / m)
    (fun S a => delta S a 1 (by rw [left, mul_one]))
    (fun S a => delta S 1 a (by rw [right, one_mul])))
  refine ⟨jin,?_⟩
  intro σ
  letI := σ.toAlgebra
  letI := vectorArchShortElliptic g₂ g₃ σ
  intro x y P Q R hp hq hr
  obtain ⟨P',Q',R',hp',hq',hr',cases⟩ := law σ x y
  rw [eq, prod] at hr'
  have h₁ : (WC).a₁ = 0 := by simp [markedShort,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  have h₂ : (WC).a₂ = 0 := by simp [markedShort,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  have h₃ : (WC).a₃ = 0 := by simp [markedShort,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  apply actionArchCases WC h₁ h₂ h₃ P Q R
  rw [actionArchRepresentative WC P P' _ hp hp', actionArchRepresentative WC Q Q' _ hq hq',
    actionArchRepresentative WC R R' _ hr hr']
  exact vectorCubicLawPoint WC h₁ h₂ h₃ P' Q' R' cases

theorem n7MilneRigidActualOrigin [Algebra K ℂ]
    (data : ∀ ell : (markedShort g₂ g₃).IsElliptic, letI := ell
      ∃ jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆,
        ActionSilverman g₂ g₃ jin ∧ N7AtlasLocalData g₂ g₃) :
    N6RawSameOrigin g₂ g₃ := by
  apply n7AtlasLocalOrigin
  intro ell
  letI := ell
  obtain ⟨jin,law,atlas⟩ := data ell
  exact ⟨n7MilneRigidActual g₂ g₃ jin law,atlas⟩

#print axioms n7MilneRigidActual
#print axioms n7MilneRigidActualOrigin
end Q484.HeightFull


