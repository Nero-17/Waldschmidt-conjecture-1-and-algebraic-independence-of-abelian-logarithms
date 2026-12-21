import Mathlib

namespace Q484.MovingCompare

theorem pairFrequencyCostN7 (J d m : ℕ) {M ρ δ ε : ℝ}
    (hM : 1 ≤ M) (he : 0 ≤ ε) (hr : ρ ≤ ε / 2)
    (hd : δ ≤ ε / (2 * ((J:ℝ)+1) * M^J * ((d:ℝ)+1) * ((m:ℝ)+1))) :
    ρ + J * M^J * (d * δ * m) ≤ ε := by
  have hM' : 0 < M := zero_lt_one.trans_le hM
  by_cases hδ : 0 ≤ δ
  · have hmul := (le_div_iff₀ (by positivity : 0 < 2 * ((J:ℝ)+1) * M^J *
        ((d:ℝ)+1) * ((m:ℝ)+1))).mp hd
    have hcost : 2 * (J * M^J * (d * δ * m)) ≤ ε := by
      apply le_trans _ hmul
      calc
        _ = δ * (2 * (J:ℝ) * M^J * d * m) := by ring
        _ ≤ _ := by gcongr <;> linarith
    linarith
  · have hn : J * M^J * (d * δ * m) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hδ)) (by positivity))
    linarith

#print axioms pairFrequencyCostN7
end Q484.MovingCompare
