import Q484.HeightComplex.PointBases
namespace Q484.Height
open Filter Q484.Scales Q484.Smooth Real

theorem chosenStageLogPrice (C₁ : ℝ) (hC : 1 ≤ C₁) (a : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ {P : ℝ},
    (m:ℝ) ≤ P → P * (smoothR m)^a ≤ (m:ℝ)^2 →
    (⌈C₁*P⌉₊:ℝ) ≤ P*(smoothR m)^2 ∧
    (C₁+1)*P*(Real.log 24+6*Real.log (2*(C₁+1)*P)) ≤ P*(smoothR m)^4 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*(C₁+1))),
    family_point_poly 3, smooth_top.eventually (eventually_ge_atTop (24+7*(C₁+1)))]
    with m hm h3 hr
  intro P hp hs
  have hm' : 2*(C₁+1) ≤ (m:ℝ) := hm
  have hp' : 1 ≤ P := by linarith
  have hr' : 1 ≤ smoothR m := by linarith
  have hrsq : 24+7*(C₁+1) ≤ (smoothR m)^2 :=
    hr.trans (le_self_pow₀ hr' (by decide : 2 ≠ 0))
  constructor
  · refine (Nat.ceil_lt_add_one (show 0 ≤ C₁*P by positivity)).le.trans ?_
    have h : C₁+1 ≤ (smoothR m)^2 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ P by linarith)]
  have hP : P ≤ (m:ℝ)^2 :=
    (le_mul_of_one_le_right (show 0 ≤ P by linarith) (one_le_pow₀ hr')).trans hs
  have hm3 : 2*(C₁+1)*P ≤ (m:ℝ)^3 := by
    rw [show (m:ℝ)^3 = (m:ℝ)*(m:ℝ)^2 by ring]
    exact mul_le_mul hm' hP (by linarith) (by positivity)
  have hlog : Real.log (2*(C₁+1)*P) ≤ (smoothR m)^2 := by
    apply Real.log_le_iff_le_exp (by positivity) |>.mpr
    refine hm3.trans (h3.trans ?_)
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos
      (by norm_num : (0:ℝ) < 2)) (sq_nonneg (smoothR m))]
  have hc : Real.log 24+6*Real.log (2*(C₁+1)*P) ≤ 7*(smoothR m)^2 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 24)]
  refine (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (C₁+1)*P)).trans ?_
  have h7 : 7*(C₁+1) ≤ (smoothR m)^2 := by linarith
  nlinarith only [mul_le_mul_of_nonneg_right h7 (by positivity : 0 ≤ P*(smoothR m)^2)]

#print axioms chosenStageLogPrice
end Q484.Height
