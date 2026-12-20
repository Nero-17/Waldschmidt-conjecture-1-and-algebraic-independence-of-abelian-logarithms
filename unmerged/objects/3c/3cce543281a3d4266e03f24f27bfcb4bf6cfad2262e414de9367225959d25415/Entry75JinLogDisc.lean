import Q484.JointCrystal.Entry75JinLogField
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

open Filter Topology
theorem entry75JinLogDisc (S : Entry75JinSelection g₂ g₃ D jin) :
    let Λ := jinLogPeriods S.data.periods
    ∃ A, SlopeDisc S.data.S A Λ.weierstrassP Λ.derivWeierstrassP S.data.ζ ⊤ := by
  intro Λ
  have hw : S.data.X = Λ.weierstrassP := S.wp.trans (jinLogPeriods_wp _).symm
  have h := S.data.disc
  rw [hw] at h
  refine ⟨_,h.nh,h.diff,h.odd,h.zero,h.one,h.coord,h.ds,?_,?_,h.dz⟩
  · intro z hz hs
    have t := h.dx z hz hs
    have e := t.deriv
    rw [PeriodPair.deriv_weierstrassP] at e
    exact e.symm ▸ t
  · intro z hz hs
    apply (h.dy z hz hs).congr_of_eventuallyEq
    filter_upwards [(h.ds z hz hs).continuousAt.eventually_ne hs] with w ne
    have e := (h.dx w (by simp) ne).deriv
    rw [PeriodPair.deriv_weierstrassP] at e
    exact e
#print axioms entry75JinLogDisc
end Q484.JointCrystal
