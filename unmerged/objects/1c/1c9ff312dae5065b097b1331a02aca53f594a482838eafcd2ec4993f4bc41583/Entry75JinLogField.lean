import Q484.JointCrystal.Entry75JinLogPoint
import Q484.HeightFull.ShortIntegralModels
namespace Q484.JointCrystal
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
variable [Algebra K ℂ] [(((markedShort g₂ g₃).baseChange K).baseChange ℂ).IsElliptic]
    (D : Type) [Field D] [CharZero D] [Algebra K D] [Algebra D ℂ]
    [IsScalarTower K D ℂ] [IsAlgClosed D] [DecidableEq D]
    (jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)

theorem entry75JinLogField (S : Entry75JinSelection g₂ g₃ D jin)
    {F : Type} [Field F] [DecidableEq F] (E : WeierstrassCurve.Affine F)
    (e : F →+* D) (he : (E.map e).toAffine = (markedShort g₂ g₃).baseChange D)
    {B : Type} [AddCommGroup B] (φ : B ≃+ E.Point) :
    let f := (algebraMap D ℂ).comp e
    let Λ := jinLogPeriods S.data.periods
    ∀ Z : B, Z ≠ 0 → ∃ z, S.data.S z ≠ 0 ∧ f (markedX (φ Z)) = Λ.weierstrassP z ∧
      f (markedY (φ Z)) = Λ.derivWeierstrassP z := by
  intro f Λ Z nz
  have logs := entry75JinLogPoint g₂ g₃ D jin S
  rw [← he] at logs
  have hn : integralPointMap E e (φ Z) ≠ 0 := by
    rw [Ne,map_eq_zero_iff _ (integralPointMap_inj E e),map_eq_zero_iff _ φ.injective]
    exact nz
  obtain ⟨z,hs,hx,hy⟩ := logs _ hn
  have ex (P : E.Point) : markedX (integralPointMap E e P) = e (markedX P) := by
    cases P with
    | zero => exact (map_zero _).symm
    | some x y h => rfl
  have ey (P : E.Point) : markedY (integralPointMap E e P) = e (markedY P) := by
    cases P with
    | zero => exact (map_zero _).symm
    | some x y h =>
      change 2 * e y = e (2*y)
      rw [map_mul,map_ofNat]
  rw [ex] at hx
  rw [ey] at hy
  exact ⟨z,hs,hx,hy⟩
#print axioms entry75JinLogField
end Q484.JointCrystal
