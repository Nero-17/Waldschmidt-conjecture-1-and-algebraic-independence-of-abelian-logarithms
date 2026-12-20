import Mathlib.NumberTheory.Padics.PadicIntegers

namespace Q484.Height

/-- A representative for the integral-unit ambiguity of the fine regulator. -/
theorem fineUnitRepresentative {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) :
    ∃ (a : ℚ) (u : ℤ_[p]ˣ), (a : ℚ_[p]) = (u.val : ℚ_[p]) * x := by
  by_cases hx : x = 0
  · exact ⟨0, 1, by simp [hx]⟩
  have hn : ‖(((p : ℚ) ^ x.valuation : ℚ) : ℚ_[p]) / x‖ = 1 := by
    rw [norm_div, Rat.cast_zpow, Rat.cast_natCast, norm_zpow, Padic.norm_p,
      Padic.norm_eq_zpow_neg_valuation hx, inv_zpow, zpow_neg]
    have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    exact div_self (inv_ne_zero (zpow_ne_zero _ hp.ne'))
  let z : ℤ_[p] := ⟨(((p : ℚ) ^ x.valuation : ℚ) : ℚ_[p]) / x, hn.le⟩
  have hz : IsUnit z := PadicInt.isUnit_iff.mpr hn
  refine ⟨(p : ℚ) ^ x.valuation, hz.unit, ?_⟩
  change _ = ((((p : ℚ) ^ x.valuation : ℚ) : ℚ_[p]) / x) * x
  exact (div_mul_cancel₀ _ hx).symm

#print axioms fineUnitRepresentative
end Q484.Height


