import Mathlib

namespace Q484.Unnumbered
open Filter

/-- ATG §15.4. Fix the program and the copy cost before choosing the scale. -/
theorem appBPadBudgetN7 {ι : Type*} {l : Filter ι} (h B : ι → ℕ)
    (code : List Bool) (copyCost : ℕ) (hh : Tendsto h l atTop)
    (pins : ∀ᶠ i in l, h i ^ 3 ≤ B i) :
    ∀ᶠ i in l, code.length ≤ h i ^ 2 ∧ copyCost * h i ^ 2 ≤ B i := by
  filter_upwards [pins, hh.eventually (eventually_ge_atTop code.length),
    hh.eventually (eventually_ge_atTop copyCost),
    hh.eventually (eventually_ge_atTop 1)] with i hb hc ht hi
  constructor
  · exact hc.trans (by simpa using
      (pow_le_pow_right₀ hi (show (1 : ℕ) ≤ 2 by decide)))
  · exact (Nat.mul_le_mul_right (h i ^ 2) ht).trans (by
      rw [← pow_succ']
      exact hb)

/-- Integer pin cap from ATG §15.1. A single polynomial lower bound on
the scale suffices even when the budget is rounded down. -/
theorem appBPadBudgetFloorN7 {ι : Type*} {l : Filter ι} (h e B : ι → ℕ)
    (c K : ℕ) (code : List Bool) (copyCost : ℕ) (hh : Tendsto h l atTop)
    (growth : ∀ᶠ i in l, h i ^ (3 + K) ≤ e i * h i ^ (10*c))
    (pins : ∀ᶠ i in l, e i * h i ^ (10*c) / h i ^ K ≤ B i) :
    ∀ᶠ i in l, code.length ≤ h i ^ 2 ∧ copyCost * h i ^ 2 ≤ B i := by
  apply appBPadBudgetN7 h B code copyCost hh
  filter_upwards [growth, pins, hh.eventually (eventually_ge_atTop 1)] with i hg hb hi
  apply le_trans _ hb
  have hp : 0 < h i := hi
  apply (Nat.le_div_iff_mul_le (show 0 < h i ^ K by positivity)).mpr
  rw [← pow_add]
  exact hg

#print axioms appBPadBudgetN7
#print axioms appBPadBudgetFloorN7
end Q484.Unnumbered
