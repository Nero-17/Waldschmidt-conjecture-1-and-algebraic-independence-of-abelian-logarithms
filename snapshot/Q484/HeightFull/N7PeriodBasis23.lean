import Q484.HeightFull.N7SelectedPeriodReal
import Q484.HeightFull.N7MilneRigidActual

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Curve Q484.Height
open Q484.AddChange Q484.AddGraph Q484.Projection.ProjectiveChart WeierstrassCurve.Projective
open Q484.JointCrystal Q484.Local Q484.AddSection Q484.HeightGrid Q484.HeightGrid.Direct
open Q484.HeightFull.MarkedArchClassical Q484.Height.MarkedProjection ActualVectorAtlas
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
attribute [local instance] ActionJinModel.group ActionJinModel.comm ActionJinModel.integral ActionJinModel.closed
set_option maxHeartbeats 18000000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {K : Type} [Field K] [NumberField K] (g₂ g₃ : K) [(markedShort g₂ g₃).IsElliptic]
local notation "WC" => (((markedShort g₂ g₃).baseChange K).baseChange ℂ).toProjective

theorem n7PeriodBasis23
    (jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)
    (silverman : ActionSilverman g₂ g₃ jin) (lattice : entry75LatticeExistence)
    (uniform : entry75ShortUniformization) (sigma : ActionArchSigma) :
    ∃ (A : AbelianVariety K) (i : jin.X ≅ A.variety),
      IsMonHom i.hom ∧ IsMonHom i.inv ∧
      Module.finrank K (lieSpace A.variety A.origin) = 1 ∧
      ∀ [IrreducibleSpace A.variety.left]
    (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] [Algebra.IsAlgebraic K L]
    (src : VectorExtension (actualBostGeomBaseN7 A L)) (hs : src.degree = 1)
    (q : ∀ F : VectorExtension A, ActualBostGeometricArrowN7 src F)
    (unique : ∀ F (g : ActualBostGeometricArrowN7 src F), g = q F),
      ∃ E : VectorExtension A, E.degree = 1 ∧ E.universal := by
  refine n7SelectedPeriodReal g₂ g₃ jin ?_ lattice uniform sigma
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
  intro σ
  letI := σ.toAlgebra
  letI := vectorArchShortElliptic g₂ g₃ σ
  change ActionArchJinLaw jin WC
  intro x y P Q R hp hq hr
  obtain ⟨P',Q',R',hp',hq',hr',cases⟩ := law σ x.toMul y.toMul
  rw [eq, prod] at hr'
  have h₁ : (WC).a₁ = 0 := by simp [markedShort,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  have h₂ : (WC).a₂ = 0 := by simp [markedShort,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  have h₃ : (WC).a₃ = 0 := by simp [markedShort,WeierstrassCurve.baseChange,WeierstrassCurve.map]

  rw [actionArchRepresentative WC P P' _ hp hp', actionArchRepresentative WC Q Q' _ hq hq',
    actionArchRepresentative WC R R' _ hr hr']
  exact vectorCubicLawPoint WC h₁ h₂ h₃ P' Q' R' cases

#print axioms n7PeriodBasis23
end Q484.HeightFull
