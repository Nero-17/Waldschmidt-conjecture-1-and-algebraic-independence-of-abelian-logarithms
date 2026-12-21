import Q484.MixedSlots.ThreeShiftFeesN7
import Q484.OneEquation.LayerBall

namespace Q484.MixedSlots
open Filter Q484.Scales Q484.QuantTheta Q484.Local Q484.Division

theorem threeShiftFieldFeesN7 {m D : ℕ → ℕ} (scale : PaperScale m D) (e₁ c : ℕ) :
    ∀ᶠ i in atTop, ∀ (F : Type) [Field F] [NumberField F],
    (Module.finrank ℚ F:ℝ) + rootDiscr F ≤ (m i:ℝ)^e₁ →
    ∀ (n : ℕ) (C u H : ℝ), 0 ≤ C → C + 193 ≤ u →
    n = ⌈smoothR (m i)^31⌉₊^2 → H ≤ (m i:ℝ)*smoothR (m i)^C →
    let Z := (m i:ℝ)*smoothR (m i)^u/4
    1 ≤ Z ∧ ballThreshold F + n * H ≤ (Z-1)*Real.log 2 ∧
    1 + c * (((n:ℝ)+1)^c * (((n:ℝ)+1)^c + 1)) ≤ (2:ℝ)^Z ∧
    Real.log ((n.factorial:ℝ)^c) / Real.log 2 ≤ Z := by
  filter_upwards [layerBallCost scale e₁, scale.m_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 64),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop (c:ℝ))]
    with i bound hm hr hc
  intro F _ _ hfield n C u H hC hu hn hH
  exact threeShiftFeesN7 hr hc hm hC hu hn hH (bound F hfield C hC)

#print axioms threeShiftFieldFeesN7
end Q484.MixedSlots
