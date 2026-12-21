import Mathlib.Analysis.InnerProductSpace.Basic
import JActualMilneZeroCut
namespace Q484.PositiveSection

theorem milneEnergyEstimate {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] (l : X → X) (d : X → Y) (u w : X) {K M : ℝ}
    (hkm : 0 < K * M) (hpos : K * M * ‖u‖ ^ 2 ≤ ‖d u‖ ^ 2)
    (energy : ‖d u‖ ^ 2 = (inner ℂ (l u) u).re) (sol : l u = w) :
    ‖d u‖ ≤ (Real.sqrt (K * M))⁻¹ * ‖w‖ := by
  have hs : 0 < Real.sqrt (K * M) := Real.sqrt_pos.2 hkm
  have hu : Real.sqrt (K * M) * ‖u‖ ≤ ‖d u‖ := by
    have hsq : (Real.sqrt (K * M) * ‖u‖) ^ 2 ≤ ‖d u‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hkm.le]
      exact hpos
    nlinarith [norm_nonneg (d u)]
  have he : ‖d u‖ ^ 2 ≤ ‖w‖ * ‖u‖ := by
    rw [energy, sol]
    exact le_trans (Complex.re_le_norm _) (norm_inner_le_norm _ _)
  rw [← div_eq_inv_mul, le_div_iff₀ hs]
  by_cases hd : ‖d u‖ = 0
  · rw [hd,zero_mul]
    exact norm_nonneg _
  have hdpos := lt_of_le_of_ne (norm_nonneg (d u)) (Ne.symm hd)
  apply le_of_mul_le_mul_right _ hdpos
  calc
    ‖d u‖ * Real.sqrt (K * M) * ‖d u‖ = Real.sqrt (K * M) * ‖d u‖ ^ 2 := by ring
    _ ≤ Real.sqrt (K * M) * (‖w‖ * ‖u‖) := mul_le_mul_of_nonneg_left he hs.le
    _ = ‖w‖ * (Real.sqrt (K * M) * ‖u‖) := by ring
    _ ≤ ‖w‖ * ‖d u‖ := mul_le_mul_of_nonneg_left hu (norm_nonneg _)

theorem milneMeanEstimate {z : ℂ} {r M C V : ℝ} {g : ℕ}
    (hr : 0 < r) (hM : 0 < M) (hC : 0 ≤ C) (hV : 0 ≤ V)
    (h : ‖z‖ ^ 2 * (r / M) ^ (2*g) ≤ C ^ 2 * V ^ 2) :
    ‖z‖ ≤ C / r ^ g * M ^ g * V := by
  have hsq : (‖z‖ * (r / M) ^ g) ^ 2 ≤ (C * V) ^ 2 := by
    rw [mul_pow ‖z‖ ((r / M) ^ g) 2, mul_pow C V 2, ← pow_mul, Nat.mul_comm g 2]
    exact h
  have hlin : ‖z‖ * (r / M) ^ g ≤ C * V := by
    nlinarith [mul_nonneg hC hV]
  rw [div_pow, ← mul_div_assoc] at hlin
  have hmul := (div_le_iff₀ (pow_pos hM g)).mp hlin
  calc
    ‖z‖ ≤ C * V * M ^ g / r ^ g := (le_div_iff₀ (pow_pos hr g)).mpr hmul
    _ = C / r ^ g * M ^ g * V := by ring

end Q484.PositiveSection
