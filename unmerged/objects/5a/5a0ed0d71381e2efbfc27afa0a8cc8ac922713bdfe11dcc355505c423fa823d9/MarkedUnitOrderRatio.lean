import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic

namespace Q484.HeightFull
open Filter Topology

theorem markedOrderRatio {N D : ℂ → ℂ} {z : ℂ}
    (hn : AnalyticAt ℂ N z) (hd : AnalyticAt ℂ D z)
    (he : analyticOrderAt N z = analyticOrderAt D z) (hf : analyticOrderAt D z ≠ ⊤) :
    ∃ U : ℂ → ℂ, AnalyticAt ℂ U z ∧ U z ≠ 0 ∧ ∀ᶠ w in 𝓝 z, N w = U w * D w := by
  have e := (Nat.cast_analyticOrderNatAt hf).symm
  obtain ⟨a,ha,ha₀,ea⟩ := hn.analyticOrderAt_eq_natCast.mp (he.trans e)
  obtain ⟨b,hb,hb₀,eb⟩ := hd.analyticOrderAt_eq_natCast.mp e
  refine ⟨fun w => a w / b w, ha.div hb hb₀,div_ne_zero ha₀ hb₀,?_⟩
  filter_upwards [ea,eb,hb.continuousAt.eventually_ne hb₀] with w h k hw
  rw [h,k,smul_eq_mul,smul_eq_mul,mul_left_comm,div_mul_cancel₀ _ hw]

#print axioms markedOrderRatio
end Q484.HeightFull
