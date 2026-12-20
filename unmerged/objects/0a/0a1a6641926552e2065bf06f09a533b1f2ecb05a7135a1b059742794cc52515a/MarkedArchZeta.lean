import Q484.HeightFull.SigmaPeriods
import Q484.HeightFull.ChartSlopeDisc
import Q484.HeightComplex.ChartGrowth

namespace Q484.HeightFull
open Q484.Height Q484.HeightGrid Filter Topology

theorem markedArchZeta {S aux X Y ζ : ℂ → ℂ} {Λ quasi : ℤ × ℤ →+ ℂ}
    (d : SlopeDisc S aux X Y ζ ⊤) (h : SigmaPeriods S Λ quasi) :
    ∀ p, S p = 0 → ∃ g : ℂ → ℂ, ContinuousAt g p ∧
      ∀ᶠ z in 𝓝 p, z ≠ p → (z-p)*ζ z = g z := by
  intro p hp
  have hn : dslope S p p ≠ 0 := by simp [dslope,h.simple p hp]
  have hc := ((h.diff.analyticAt p).dslope p).continuousAt
  refine ⟨fun z => deriv S z / dslope S p z,
    (h.diff.analyticAt p).deriv.continuousAt.div hc hn, ?_⟩
  filter_upwards [hc.eventually_ne hn] with z hz
  intro he
  have hd : dslope S p z = (z-p)⁻¹ * S z := by
    simp only [dslope,Function.update_of_ne he,slope_def_module,hp,sub_zero,smul_eq_mul]
  have hs : S z ≠ 0 := right_ne_zero_of_mul (hd ▸ hz : (z-p)⁻¹ * S z ≠ 0)
  rw [(d.ds z (by simp) hs).deriv,hd]
  have hzp := sub_ne_zero.mpr he
  field_simp

#print axioms markedArchZeta
end Q484.HeightFull
