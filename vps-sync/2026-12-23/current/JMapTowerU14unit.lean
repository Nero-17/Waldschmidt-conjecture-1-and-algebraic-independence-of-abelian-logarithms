import Mathlib

namespace Q484.Height
variable {p : ℕ} [Fact p.Prime]

/-- Multiplying the given representative by an integral unit produces the
rational power of p having its valuation, also for negative valuations. -/
theorem u14_unit_representative (x : ℚ_[p]) (hx : x ≠ 0) :
    ∃ q : ℚ, q ≠ 0 ∧ q = (p : ℚ) ^ x.valuation ∧
      ∃ u : ℤ_[p]ˣ, (q : ℚ_[p]) = x * ((u : ℤ_[p]) : ℚ_[p]) := by
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have he : ‖(p : ℚ_[p]) ^ x.valuation / x‖ = 1 := by
    rw [norm_div, Padic.norm_p_zpow, ← Padic.norm_eq_zpow_neg_valuation hx,
      div_self (norm_ne_zero_iff.mpr hx)]
  refine ⟨(p : ℚ) ^ x.valuation, zpow_ne_zero _ hp, rfl, PadicInt.mkUnits he, ?_⟩
  rw [PadicInt.mkUnits_eq, Rat.cast_zpow, Rat.cast_natCast, mul_div_cancel₀ _ hx]

end Q484.Height
