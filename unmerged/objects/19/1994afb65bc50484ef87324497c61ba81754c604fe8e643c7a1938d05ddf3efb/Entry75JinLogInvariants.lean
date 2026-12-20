import Q484.JointCrystal.Entry75JinLogPoint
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

theorem entry75JinLogInvariants (S : Entry75JinSelection g₂ g₃ D jin) :
    let Λ := jinLogPeriods S.data.periods
    algebraMap K ℂ g₂ = Λ.g₂ ∧ algebraMap K ℂ g₃ = Λ.g₃ := by
  intro Λ
  have h (x : D) :
      algebraMap K ℂ g₂ * algebraMap D ℂ x + algebraMap K ℂ g₃ =
      Λ.g₂ * algebraMap D ℂ x + Λ.g₃ := by
    obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq
      (x^3 - algebraMap K D g₂ / 4 * x - algebraMap K D g₃ / 4) (by decide : 0 < (2:ℕ))
    have he : ((markedShort g₂ g₃).baseChange D).Nonsingular x y := by
      letI : ((markedShort g₂ g₃).baseChange D).IsElliptic := by
        change ((markedShort g₂ g₃).map (algebraMap K D)).IsElliptic
        constructor
        rw [WeierstrassCurve.map_Δ]
        exact (WeierstrassCurve.isUnit_Δ (markedShort g₂ g₃)).map _
      apply ((markedShort g₂ g₃).baseChange D).equation_iff_nonsingular.mp
      rw [equation_iff]
      simp only [markedShort,WeierstrassCurve.baseChange,WeierstrassCurve.map,
        map_zero,map_div₀,map_neg,map_ofNat]
      linear_combination hy
    obtain ⟨z,hs,ex,ey⟩ := entry75JinLogPoint g₂ g₃ D jin S (.some x y he) (by intro e; cases e)
    change algebraMap D ℂ x = Λ.weierstrassP z at ex
    change algebraMap D ℂ (2*y) = Λ.derivWeierstrassP z at ey
    have hz := Λ.derivWeierstrassP_sq z (fun e => hs ((entry75JinLogAff g₂ g₃ D jin S).1 z e))
    rw [← ex,← ey,map_mul,map_ofNat] at hz
    have hy' := congrArg (algebraMap D ℂ) hy
    simp only [map_pow,map_sub,map_mul,map_div₀,map_ofNat,← IsScalarTower.algebraMap_apply K D ℂ] at hy'
    linear_combination 4 * hy' - hz
  have e := h 0
  have f := h 1
  simp only [map_zero,mul_zero,zero_add] at e
  simp only [map_one,mul_one,e,add_left_inj] at f
  exact ⟨f,e⟩
#print axioms entry75JinLogInvariants
end Q484.JointCrystal
