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

open Q484.Crystal
theorem entry75JinLogShort (S : Entry75JinSelection g₂ g₃ D jin)
    {F : Type} [Field F] (E : WeierstrassCurve.Affine F)
    (e : F →+* D) (same : (E.map e).toAffine = (markedShort g₂ g₃).baseChange D) :
    let f := (algebraMap D ℂ).comp e
    let Λ := jinLogPeriods S.data.periods
    ∃ π : ℂ →+ (E.map f).toAffine.Point, (∀ z, π z = 0 ↔ z ∈ Λ.lattice) ∧
      (∀ z ∉ Λ.lattice, Λ.weierstrassP z = affineCoords (E.map f).toAffine (π z) false ∧
        Λ.derivWeierstrassP z = 2*affineCoords (E.map f).toAffine (π z) true) ∧
      Function.Surjective π := by
  intro f Λ
  have eq : (E.map f).toAffine = ((markedShort g₂ g₃).baseChange D).baseChange ℂ := by
    rw [← same]
    rfl
  rw [eq]
  obtain ⟨zero,aff,_⟩ := entry75JinLogAff g₂ g₃ D jin S
  refine ⟨S.d.exp,?_,?_,S.d.hexp⟩
  · intro z
    constructor
    · intro hz
      obtain ⟨⟨m,n⟩,he⟩ := (S.d.exactness z).mp hz
      rw [S.period,S.data.eq] at he
      exact Λ.mem_lattice.mpr ⟨m,n,he⟩
    · intro hz
      exact (S.zero z).mp (zero z hz)
  · intro z hz
    have hs : S.data.S z ≠ 0 := by
      intro h
      obtain ⟨⟨m,n⟩,he⟩ := (S.d.exactness z).mp ((S.zero z).mp h)
      rw [S.period,S.data.eq] at he
      exact hz (Λ.mem_lattice.mpr ⟨m,n,he⟩)
    obtain ⟨h,he⟩ := aff z hs
    rw [he]
    exact ⟨rfl,(mul_div_cancel₀ _ (two_ne_zero : (2:ℂ) ≠ 0)).symm⟩
#print axioms entry75JinLogShort
end Q484.JointCrystal
