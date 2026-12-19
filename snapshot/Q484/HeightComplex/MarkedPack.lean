import Q484.Scales.Paper
import Q484.MovingCompare.Spaces

namespace Q484.Height
open Q484.Scales Q484.MovingCompare Filter

set_option maxHeartbeats 800000
theorem hpMarkedPack {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    (d k w : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∀ᶠ i in atTop,
      let m := seq i
      let P := (m:ℝ)*((deg i:ℝ)^((1+θ)/2))^(2*exponent d k)
      (m:ℝ) ≤ P ∧ P*smoothR m^(w+154+50) ≤ (m:ℝ)^2 := by
  let a := ((1+θ)/2)*(2*exponent d k)
  filter_upwards [scale.D_top.eventually (eventually_ge_atTop 1),
    (scale.R_D ((w+154+50 : ℕ):ℝ) one_pos).def one_pos,
    (scale.D_m (a+1) one_pos).def one_pos] with i hd hR hD
  intro m P
  have hd' : (1:ℝ) ≤ deg i := by exact_mod_cast hd
  have h₁ : smoothR m^(w+154+50) ≤ (deg i:ℝ) := by
    simpa only [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs, Nat.abs_cast,
      abs_of_pos (pow_pos (smoothR_pos _) _), one_mul] using hR
  have h₂ : (deg i:ℝ)^(a+1) ≤ (m:ℝ) := by
    simpa only [Real.rpow_one, Real.norm_eq_abs, Nat.abs_cast, one_mul,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using hD
  have hP : P = (m:ℝ)*(deg i:ℝ)^a := by
    unfold P a
    rw [Real.rpow_mul (Nat.cast_nonneg _)]
  rw [hP]
  constructor
  · exact le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow hd'
      (by unfold a exponent; positivity))
  · rw [mul_assoc, sq]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    refine (mul_le_mul_of_nonneg_left h₁ (Real.rpow_nonneg (Nat.cast_nonneg _) a)).trans ?_
    rw [Real.rpow_add (zero_lt_one.trans_le hd'), Real.rpow_one] at h₂
    exact h₂

#print axioms hpMarkedPack
end Q484.Height
