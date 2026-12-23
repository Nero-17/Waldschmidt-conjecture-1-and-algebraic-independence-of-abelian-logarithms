import Q484.Quant.Precision
open Filter Asymptotics
open scoped Topology
namespace Q484.Quant
theorem n15_precision {m D R U : ℕ → ℝ} {θ a : ℝ}
    (hθ : 0 < θ) (ha : 0 < a) (hD : Tendsto D atTop atTop)
    (hm : ∀ᶠ n in atTop, 1 ≤ m n)
    (hU : ∀ᶠ n in atTop, 1 ≤ U n ∧ U n ≤ R n)
    (hlog : (fun n => Real.log (R n)) =o[atTop] (fun n => Real.log (D n)))
    (k : ℕ) :
    Tendsto (fun n => m n * R n ^ k / tracePrecision (m n) (D n) θ a) atTop (𝓝 0) ∧
    Tendsto (fun n => tracePrecision (m n) (D n) θ a /
      (D n ^ (-a) * comparisonPrecision (m n) (D n) θ a)) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, m n / (m n + tracePrecision (m n) (D n) θ a) ≤
      D n ^ (-(θ * a / 2))) ∧
    Tendsto (fun n => U n ^ k * (m n / (m n + tracePrecision (m n) (D n) θ a)))
      atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, m n * R n ^ k + tracePrecision (m n) (D n) θ a ≤
      comparisonPrecision (m n) (D n) θ a) ∧
    Tendsto (fun n => m n * R n ^ k / comparisonPrecision (m n) (D n) θ a)
      atTop (𝓝 0) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := precision_limits hθ ha hD hm hU hlog k
  have cost := lift_cost_eventually hθ ha hD hm hU hlog k
  refine ⟨h₁,h₂,h₃,h₄,cost,?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁ ?_ ?_
  · filter_upwards [hm,hU,hD.eventually (eventually_gt_atTop 0)] with n hn hu hd
    have hm0 := zero_lt_one.trans_le hn
    have hr := zero_lt_one.trans_le (hu.1.trans hu.2)
    unfold comparisonPrecision
    positivity
  · filter_upwards [hm,hU,hD.eventually (eventually_gt_atTop 0),cost] with n hn hu hd hc
    have hm0 := zero_lt_one.trans_le hn
    have hr := zero_lt_one.trans_le (hu.1.trans hu.2)
    have hq : 0 < tracePrecision (m n) (D n) θ a :=
      lt_of_lt_of_le (by positivity : 0 < m n * D n ^ (θ * a / 2)) (Nat.le_ceil _)
    have hp : 0 ≤ m n * R n ^ k := by positivity
    exact div_le_div_of_nonneg_left hp hq ((le_add_of_nonneg_left hp).trans hc)
#print axioms n15_precision
end Q484.Quant
