import Q484.HeightFull.GridVectorOutside
import Q484.HeightFull.LongDiskPoles
import Q484.HeightFull.MarkedCurvePoints
import Q484.HeightFull.HpReceiveRate
namespace Q484.HeightFull
open Q484.Height Q484.HeightDisk Q484.Crystal WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 1600000
theorem markedReceiveDisk {L F V B Cp : Type} [Field L] [Field F] [CharZero F] [Algebra L F]
    [DecidableEq F] [AddCommGroup B] [NontriviallyNormedField Cp] [CharZero Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] (q : ℕ) [Fact q.Prime] [NormedAlgebra ℚ_[q] Cp]
    (g₂ g₃ : L) (σ : V → F →+* Cp) (aff : B →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective aff)
    (M : WeierstrassCurve F) [M.IsElliptic] [((markedShort g₂ g₃).baseChange F).IsElliptic]
    (h1 : ((markedShort g₂ g₃).baseChange F).a₁ = 0)
    (h2 : ((markedShort g₂ g₃).baseChange F).a₂ = 0)
    (h3 : ((markedShort g₂ g₃).baseChange F).a₃ = 0)
    (h4 : ((markedShort g₂ g₃).baseChange F).a₄ = -M.c₄/48)
    (h6 : ((markedShort g₂ g₃).baseChange F).a₆ = -M.c₆/864)
    (a1 : ∀ v, ‖σ v M.a₁‖ ≤ 1) (a2 : ∀ v, ‖σ v M.a₂‖ ≤ 1)
    (a3 : ∀ v, ‖σ v M.a₃‖ ≤ 1) (a4 : ∀ v, ‖σ v M.a₄‖ ≤ 1)
    (a6 : ∀ v, ‖σ v M.a₆‖ ≤ 1) :
    ∃ disk : ∀ v, AddSubgroup (M.map (σ v)).toAffine.Point,
    (∀ v P, P ∈ disk v ↔ P = 0 ∨
      ∃ (x y : Cp) (h : (M.map (σ v)).toAffine.Nonsingular x y), P = .some x y h ∧ (q:ℝ)^12 ≤ ‖x‖) ∧
    ∀ N : ℕ, ¬ q ∣ N → ∀ v, ∀ z ∈
      ((disk v).comap ((jetPointMap M (σ v)).comp
        ((gridModelEquiv M.toAffine ((markedShort g₂ g₃).baseChange F) h1 h2 h3 h4 h6).symm.toAddMonoidHom.comp aff))),
      N • z = 0 → z = 0 := by
  choose W T hw ht H φ hφ mem using fun v =>
    longGroupEquiv q (M.map (σ v)) (a1 v) (a2 v) (a3 v) (a4 v) (a6 v)
  refine ⟨H,mem,?_⟩
  intro N cop v z hz he
  let e := (gridModelEquiv M.toAffine ((markedShort g₂ g₃).baseChange F) h1 h2 h3 h4 h6).symm
  let f := (jetPointMap M (σ v)).comp (e.toAddMonoidHom.comp aff)
  have hf : Function.Injective f := (jetPointMap_inj M (σ v)).comp (e.injective.comp inj)
  apply hf
  rw [map_zero]
  exact longDiskFree q (H v) (φ v) N cop (f z) hz (by rw [← map_nsmul,he,map_zero])
#print axioms markedReceiveDisk
end Q484.HeightFull
