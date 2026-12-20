import Q484.Scales.Base

namespace Q484.Scales

theorem cm_preceding_cutoff {b t j : ℕ} (hb : 0 < b) (ht : 1 ≤ t) :
    ∀ i < j, cutoff b t i ≤ (2:ℤ)^(count b t j) := by
  intro i hi
  unfold cutoff
  apply pow_le_pow_right₀ (by norm_num)
  calc
    window b t i ^ 2 ≤ t * window b t i ^ 2 := by
      simpa only [one_mul] using Nat.mul_le_mul_right (window b t i ^ 2) ht
    _ ≤ count b t (i+1) := prev_window hb ht i
    _ ≤ count b t j := by
      unfold count step
      exact Nat.pow_le_pow_right ht (Nat.pow_le_pow_right (by omega) hi)

end Q484.Scales
