import JLTreeLoss

namespace Q484.Crystal.NeroFirstCopy
open Filter

theorem selector_threshold_eventually_JL {α : Type*} {l : Filter α}
    {U : α → ℝ} (hU : Tendsto U l atTop) {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∀ᶠ i in l, 2 ≤ U i ∧ 4 * (C + 1) ≤ c * U i ^ (59 : ℕ) := by
  filter_upwards [hU.eventually (eventually_ge_atTop (2 : ℝ)),
    hU.eventually (eventually_ge_atTop (4 * (C + 1) / c))] with i hi h
  refine ⟨hi, ((div_le_iff₀ hc).mp h).trans ?_⟩
  rw [mul_comm (U i) c]
  apply mul_le_mul_of_nonneg_left _ hc.le
  exact le_self_pow₀ (by linarith only [hi]) (by decide)

end Q484.Crystal.NeroFirstCopy
