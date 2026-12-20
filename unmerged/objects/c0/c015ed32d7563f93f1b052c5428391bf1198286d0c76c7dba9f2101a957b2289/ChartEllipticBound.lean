import Q484.HeightComplex.ChartPhysicalBound
import Q484.HeightComplex.ChartNumerator

namespace Q484.Height.MarkedProjection
open Q484.Scales Filter
variable {I : Type} {K : I → Type} {d : ℕ}
set_option maxHeartbeats 1600000

theorem FrameForms.ellipticBound (A : FrameForms K d) (E : EllipticChart K) (i : I) :
    ∀ᶠ m : ℕ in atTop, ∀ p, ‖p‖ ≤ 2 → E.S (A.z i p) ≠ 0 →
    ‖(E.S (A.z i p))⁻¹‖ ≤ smoothR m ^ 51 →
    ‖A.t i p - E.ζ (A.z i p)‖ ≤ smoothR m ^ 154 ∧
    ‖E.X (A.z i p)‖ ≤ smoothR m ^ 154 ∧ ‖E.Y (A.z i p)‖ ≤ smoothR m ^ 154 := by
  obtain ⟨U,V,hu,hv,hxy⟩ := E.numerators
  have hz := (A.z i).continuous_of_finiteDimensional
  have hd : Continuous (deriv E.S) :=
    continuous_iff_continuousAt.mpr fun z => (E.hd.analyticAt z).deriv.continuousAt
  filter_upwards [chartCompact _ (hu.comp hz),chartCompact _ (hv.comp hz),
    chartCompact _ (((A.t i).continuous_of_finiteDimensional.mul
      (E.hd.continuous.comp hz)).sub (hd.comp hz)),
    smooth_top.eventually (eventually_ge_atTop 1)] with m hU hV hT hr
  intro p hp hn hs
  have ho : ‖(1 : ℂ)‖ ≤ smoothR m ^ 51 := by rw [norm_one]; exact one_le_pow₀ hr
  obtain ⟨hx,hy⟩ := hxy _ hn
  refine ⟨?_,?_,?_⟩
  · rw [← E.hlog _ hn, ← mul_div_cancel_right₀ (A.t i p) hn, ← sub_div, div_eq_mul_inv]
    simpa only [Function.comp_apply,Pi.sub_apply,Pi.mul_apply,mul_one] using chartProduct hr (hT p hp) hs ho ho
  · rw [hx,div_eq_mul_inv,← inv_pow,sq,← mul_assoc]
    simpa only [Function.comp_apply,mul_one] using chartProduct hr (hU p hp) hs hs ho
  · rw [hy,div_eq_mul_inv,← inv_pow,pow_succ,sq,← mul_assoc,← mul_assoc]
    exact chartProduct hr (hV p hp) hs hs hs

end Q484.Height.MarkedProjection
