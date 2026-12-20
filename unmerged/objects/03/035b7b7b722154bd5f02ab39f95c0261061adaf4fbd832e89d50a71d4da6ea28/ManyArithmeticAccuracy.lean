import Q484.Quant.DiscError
namespace Q484.JointCrystal
open Real
set_option maxHeartbeats 1400000 in
theorem many_arithmetic_accuracy {P R E τ U rows count price B : ℝ} {t : ℕ}
    (hu : 40 ≤ U) (hp : U^391 ≤ P) (hr : 8 ≤ R) (he : 0 ≤ E)
    (ht : (t : ℝ) ≤ R) (htp : (t : ℝ) ≤ (2:ℝ)^P) (hτ : E+2 ≤ τ)
    (hr₀ : 0 ≤ rows) (hr₁ : rows ≤ (2:ℝ)^P)
    (hc₀ : 0 ≤ count) (hc₁ : count ≤ (2:ℝ)^P)
    (hpr : 0 ≤ price) (hpr' : price ≤ (2:ℝ)^(P*R^E))
    (hb : 0 ≤ B) (hb' : B ≤ (2:ℝ)^(P*R^E)) :
    rows * (2 * (count * (price * (t * (2:ℝ)^(-(P*R^τ)) * B ^ t)))) +
      (2:ℝ)^(-(U^391)) ≤ (2:ℝ)^(-(U^390)) := by
  have hu₁ : 1 ≤ U := by linarith
  have hp₁ : 1 ≤ P := (one_le_pow₀ hu₁).trans hp
  have hp₀ : 0 ≤ P := zero_le_one.trans hp₁
  have hr₁' : 1 ≤ R := by linarith
  have hr₀' : 0 < R := by linarith
  have hpe : P ≤ P*R^E := le_mul_of_one_le_right hp₀ (one_le_rpow hr₁' he)
  have htau := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hr₁' hτ) hp₀
  rw [rpow_add hr₀',rpow_two] at htau
  have hg : P+ (1 + (P + (P*R^E + (P + -(P*R^τ) + P*R^E*t)))) ≤ -(U^391) := by
    have ha := mul_le_mul_of_nonneg_left hr (show 0 ≤ P*R^E by positivity)
    have hb₀ := mul_le_mul_of_nonneg_left hr (show 0 ≤ P*R^E*R by positivity)
    have hc := mul_le_mul_of_nonneg_left ht (show 0 ≤ P*R^E by positivity)
    linarith only [hp,hp₁,hpe,htau,ha,hb₀,hc]
  have h₂ : (0:ℝ) < 2 := by norm_num
  have h : rows * (2 * (count * (price * (t * (2:ℝ)^(-(P*R^τ)) * B ^ t)))) ≤
      (2:ℝ)^(-(U^391)) := by
    refine (mul_le_mul hr₁ (mul_le_mul_of_nonneg_left (mul_le_mul hc₁
      (mul_le_mul hpr' (mul_le_mul (mul_le_mul_of_nonneg_right htp (by positivity))
        (pow_le_pow_left₀ hb hb' t) (by positivity) (by positivity)) (by positivity) (by positivity))
      (by positivity) (by positivity)) (by norm_num : (0:ℝ) ≤ 2)) (by positivity) (by positivity)).trans ?_
    rw [← rpow_mul_natCast h₂.le,← rpow_add h₂,← rpow_add h₂,← rpow_add h₂,← rpow_add h₂]
    conv_lhs => rhs; lhs; rw [← rpow_one (2:ℝ)]
    rw [← rpow_add h₂,← rpow_add h₂]
    exact rpow_le_rpow_of_exponent_le (by norm_num) hg
  refine (add_le_add h le_rfl).trans ?_
  rw [← two_mul,show (2:ℝ) * 2^(-(U^391)) = 2^(1 + -(U^391)) by rw [rpow_add h₂,rpow_one]]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  rw [show U^391 = U^390*U by rw [pow_succ]]
  nlinarith only [one_le_pow₀ (n:=390) hu₁,hu]
end Q484.JointCrystal

