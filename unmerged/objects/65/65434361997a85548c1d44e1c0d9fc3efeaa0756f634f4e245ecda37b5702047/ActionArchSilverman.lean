import Q484.HeightFull.ActionArchInput
import Q484.HeightFull.ActionArchAxes
import Q484.HeightFull.ActionArchRepresentative
namespace Q484.HeightFull
open Q484.HeightFull Q484.JointCrystal WeierstrassCurve.Affine
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.HeightGrid Q484.Height
open Q484.Curve Q484.Main
open scoped CategoryTheory.MonObj Classical
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {K : Type} [Field K] [NumberField K] (g₂ g₃ : K)
variable [((markedShort g₂ g₃)).IsElliptic]
attribute [local instance] ActionJinModel.group ActionJinModel.comm
local notation "WC" => (((markedShort g₂ g₃).baseChange K).baseChange ℂ).toProjective

open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory

/-- Silverman III.2.3 and III.3.6 on the short plane cubic with Jin's marked origin. -/
def ActionSilverman (jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆) : Prop :=
  ∃ op : jin.X ⊗ jin.X ⟶ jin.X,
    (∀ (T : Over (Spec (.of K))) (x : T ⟶ jin.X), lift x (1 : T ⟶ jin.X) ≫ op = x) ∧
    (∀ (T : Over (Spec (.of K))) (x : T ⟶ jin.X), lift (1 : T ⟶ jin.X) x ≫ op = x) ∧
    ∀ σ : K →+* ℂ, letI := σ.toAlgebra; letI := vectorArchShortElliptic g₂ g₃ σ
    ∀ x y : Over.mk (fieldSpecMap K ℂ) ⟶ jin.X,
      ∃ P Q R : ellipticTriple WC,
        Normalized (L := ℂ) (K := K) (I := Fin 3) (x.left ≫ jin.i) P.val ∧
        Normalized (L := ℂ) (K := K) (I := Fin 3) (y.left ≫ jin.i) Q.val ∧
        Normalized (L := ℂ) (K := K) (I := Fin 3) ((lift x y ≫ op).left ≫ jin.i) R.val ∧
        vectorCubicCases (WC).a₄ P.val Q.val R.val

theorem actionArchSilverman (jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)
    (silverman : ActionSilverman g₂ g₃ jin) (rigid : ActionSquareRigidity jin.X) :
    ActionArchLaw g₂ g₃ jin := by
  obtain ⟨op,left,right,law⟩ := silverman
  intro σ
  letI := σ.toAlgebra
  letI := vectorArchShortElliptic g₂ g₃ σ
  change ActionArchJinLaw jin WC
  intro x y P Q R hp hq hr
  obtain ⟨P',Q',R',hp',hq',hr',cases⟩ := law σ x.toMul y.toMul
  rw [actionArchAxes op left right rigid _ x.toMul y.toMul] at hr'
  have h₁ : (WC).a₁ = 0 := by simp [markedShort,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  have h₂ : (WC).a₂ = 0 := by simp [markedShort,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  have h₃ : (WC).a₃ = 0 := by simp [markedShort,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  rw [actionArchRepresentative WC P P' _ hp hp', actionArchRepresentative WC Q Q' _ hq hq',
    actionArchRepresentative WC R R' _ hr hr']
  exact vectorCubicLawPoint WC h₁ h₂ h₃ P' Q' R' cases

#print axioms actionArchSilverman
end Q484.HeightFull
