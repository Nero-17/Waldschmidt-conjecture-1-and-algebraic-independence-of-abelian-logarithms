import Q484.JointCrystal.Entry75JinSelection
import Q484.HeightFull.VectorArchWp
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

noncomputable def jinLogPeriods (P : FW.Periods) : PeriodPair := ⟨P.a,P.b,by
  apply Fintype.linearIndependent_iff.mpr
  intro f hf i
  obtain ⟨h,k⟩ := P.independent (f 0) (f 1) (by simpa [Fin.sum_univ_two,Complex.real_smul] using hf)
  fin_cases i
  · exact h
  · exact k⟩

theorem jinLogPeriods_wp (P : FW.Periods) : (jinLogPeriods P).weierstrassP = FW.wp P := by
  unfold jinLogPeriods
  rw [vectorArchWp]
  rfl

theorem entry75JinLogPoint (S : Entry75JinSelection g₂ g₃ D jin)
    (Z : ((markedShort g₂ g₃).baseChange D).Point) (nz : Z ≠ 0) :
    ∃ z, S.data.S z ≠ 0 ∧ algebraMap D ℂ (markedX Z) = (jinLogPeriods S.data.periods).weierstrassP z ∧
      algebraMap D ℂ (markedY Z) = (jinLogPeriods S.data.periods).derivWeierstrassP z := by
  obtain ⟨z,hz⟩ := S.d.hexp (complexPointEmbedding (markedShort g₂ g₃) D Z)
  have hs : S.data.S z ≠ 0 := by
    rw [Ne,S.zero,hz,map_eq_zero_iff _ (complexPointEmbedding_injective _ _)]
    exact nz
  obtain ⟨h,aff⟩ := S.aff z hs
  have ex : markedX (complexPointEmbedding (markedShort g₂ g₃) D Z) = algebraMap D ℂ (markedX Z) := by
    cases Z with
    | zero => exact (map_zero _).symm
    | some x y he => rfl
  have ey : markedY (complexPointEmbedding (markedShort g₂ g₃) D Z) = algebraMap D ℂ (markedY Z) := by
    cases Z with
    | zero => exact (map_zero _).symm
    | some x y he =>
      change 2 * algebraMap D ℂ y = algebraMap D ℂ (2*y)
      rw [map_mul,map_ofNat]
  rw [← hz,aff] at ex ey
  change 2 * (S.data.Y z / 2) = _ at ey
  rw [mul_div_cancel₀ _ (two_ne_zero : (2:ℂ) ≠ 0)] at ey
  have hw : S.data.X = (jinLogPeriods S.data.periods).weierstrassP :=
    S.wp.trans (jinLogPeriods_wp _).symm
  refine ⟨z,hs,ex.symm.trans (congrFun hw z),ey.symm.trans ?_⟩
  have hd := (S.data.disc.dx z (by simp) hs).deriv
  rw [hw,PeriodPair.deriv_weierstrassP] at hd
  exact hd.symm

theorem entry75JinLogAff (S : Entry75JinSelection g₂ g₃ D jin) :
    let Λ := jinLogPeriods S.data.periods
    (∀ z ∈ Λ.lattice, S.data.S z = 0) ∧
    (∀ z, S.data.S z ≠ 0 → ∃ h, S.d.exp z = .some (Λ.weierstrassP z) (Λ.derivWeierstrassP z/2) h) ∧
    (∀ z, S.data.S z ≠ 0 → HasDerivAt S.data.ζ (-Λ.weierstrassP z) z) := by
  intro Λ
  have hw : S.data.X = Λ.weierstrassP := S.wp.trans (jinLogPeriods_wp _).symm
  refine ⟨?_,?_,?_⟩
  · intro z hz
    obtain ⟨m,n,he⟩ := Λ.mem_lattice.mp hz
    apply (S.zero z).mpr
    apply (S.d.exactness z).mpr
    refine ⟨(m,n),?_⟩
    rw [S.period,S.data.eq]
    exact he
  · intro z hz
    have hd := (S.data.disc.dx z (by simp) hz).deriv
    rw [hw,PeriodPair.deriv_weierstrassP] at hd
    rw [hd,← hw]
    exact S.aff z hz
  · intro z hz
    rw [← hw]
    exact S.deriv z hz

#print axioms entry75JinLogAff
#print axioms entry75JinLogPoint
end Q484.JointCrystal
