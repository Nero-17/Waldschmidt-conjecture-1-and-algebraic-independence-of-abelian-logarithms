import JActualAppStationCost
namespace Q484.Spectral
open Real

theorem actualStepPrice29 (a main correction price budget ℓ U : ℝ)
    (hu : 1 ≤ U) (hl : 0 ≤ ℓ) (hm : main ≤ budget)
    (hc : correction ≤ budget - 350*ℓ*logb 2 U)
    (zero : a = 0 → price ≤ max main correction)
    (positive : 0 < a → price ≤ a*logb 2 ((2:ℝ)^(main/a) + (2:ℝ)^(correction/a))) :
    (a = 0 → price-budget ≤ 0) ∧
    (0 < a → price-budget ≤ a*logb 2 (1+(2:ℝ)^(-350*ℓ*logb 2 U/a))) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  constructor
  · intro ha
    have hn : 0 ≤ logb 2 U := div_nonneg (log_nonneg hu) h2.le
    exact sub_nonpos.mpr ((zero ha).trans (max_le hm (hc.trans (sub_le_self _ (by positivity)))))
  · intro ha
    have hpow : (2:ℝ)^(main/a) + (2:ℝ)^(correction/a) ≤
        (2:ℝ)^(budget/a)*(1+(2:ℝ)^(-350*ℓ*logb 2 U/a)) := by
      rw [mul_add, mul_one, ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      refine add_le_add (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (div_le_div_of_nonneg_right hm ha.le)) ?_
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith only [hc]) ha.le
    have hlog := div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hpow) h2.le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by norm_num)] at hlog
    have h := (positive ha).trans (mul_le_mul_of_nonneg_left hlog ha.le)
    rw [add_div, mul_add, show a * (budget / a * log 2 / log 2) = budget by field_simp [ha.ne', h2.ne']] at h
    exact sub_le_iff_le_add.mpr (by rw [add_comm]; exact h)

theorem actualStepSum29 {ι : Type} (s : Finset ι) (price budget : ι → ℝ)
    (total overhead w t γ C U : ℝ)
    (contract : total ≤ overhead + ∑ i ∈ s, price i)
    (wire : overhead + ∑ i ∈ s, budget i ≤ w-t*γ/2+C*U) :
    total ≤ w-t*γ/2+C*U + ∑ i ∈ s, (price i-budget i) := by
  rw [Finset.sum_sub_distrib]
  linarith only [contract,wire]

#print axioms actualStepPrice29
#print axioms actualStepSum29
end Q484.Spectral
