import Q484.Local.BallPlaces
namespace Q484.Signed.Direct
open Q484.Local
set_option maxHeartbeats 2400000
theorem oddLiftCost (F Y : Type) [Field F] [NumberField F] [Fintype Y]
    (q : ℕ) (M P : ℝ) (hq : 1 < q) (hM : 0 ≤ M) (hP : 0 ≤ P) :
    let e := ⌈M/(Real.log q / Real.log 2)⌉₊
    let m := 2*e + ⌈40*P/(Real.log q / Real.log 2)⌉₊+1
    let archLift := (Fintype.card Y : ℝ) * (Real.exp (ballThreshold F) * (q:ℝ)^m / (q:ℝ)^e)^2
    let costLift := 2 * (e:ℝ) * Real.log q + Real.log (max 1 archLift)
    let bound := 4*M + 80*P + 8*Real.logb 2 q + Real.logb 2 (Fintype.card Y) +
      2 * (ballThreshold F / Real.log 2)
    Real.logb 2 archLift ≤ bound ∧ costLift / Real.log 2 ≤ bound ∧ archLift ≤ (2:ℝ)^bound := by
  intro e m
  have hq₁ : 1 < (q:ℝ) := by exact_mod_cast hq
  have hq₀ : 0 < (q:ℝ) := by linarith
  have hl := Real.log_pos hq₁
  have h₂ := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hu (a : ℝ) (ha : 0 ≤ a) :
      (⌈a / (Real.log q / Real.log 2)⌉₊:ℝ) * Real.log q ≤ a*Real.log 2 + Real.log q := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ a / (Real.log q / Real.log 2) by positivity)
    rw [div_div_eq_mul_div] at hc
    have hc' := (lt_div_iff₀ hl).mp (show (⌈a / (Real.log q / Real.log 2)⌉₊:ℝ) - 1 <
      a*Real.log 2/Real.log q by rw [div_div_eq_mul_div]; linarith)
    linarith
  have hm : (m:ℝ)*Real.log q ≤ (2*M+40*P)*Real.log 2+4*Real.log q := by
    unfold m e
    push_cast
    linarith [hu M hM, hu (40*P) (by positivity)]

  intro archLift costLift bound
  have hb : 0 ≤ ballThreshold F / Real.log 2 := by
    rw [ballThreshold_binary]
    have hd : (1:ℝ) ≤ Module.finrank ℚ F := by
      exact_mod_cast (show 1 ≤ Module.finrank ℚ F from Module.finrank_pos)
    have hΔ : (1:ℝ) ≤ |(NumberField.discr F : ℝ)| := by
      exact_mod_cast (Int.one_le_abs (NumberField.discr_ne_zero F))
    exact add_nonneg (Real.logb_nonneg (by norm_num) hd)
      (div_nonneg (Real.logb_nonneg (by norm_num) hΔ) (by positivity))
  have hy : 0 ≤ Real.log (Fintype.card Y) := by
    by_cases h : Fintype.card Y = 0
    · simp [h]
    exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
  have he : 0 ≤ 2 * (e:ℝ) * Real.log q := by positivity
  have hc : costLift / Real.log 2 ≤ bound := by
    rw [div_le_iff₀ h₂]
    unfold costLift bound Real.logb
    simp only [add_mul, mul_assoc, div_mul_cancel₀ _ h₂.ne']
    rcases le_total archLift 1 with h|h
    · rw [max_eq_left h, Real.log_one, add_zero]
      have hh : 0 ≤ ballThreshold F := by simpa using (le_div_iff₀ h₂).mp hb
      have h₀ := hu M hM
      unfold e
      linarith only [h₀, hh, hy, mul_nonneg hM h₂.le, mul_nonneg hP h₂.le, hl]
    · rw [max_eq_right h]
      have hcard : (Fintype.card Y : ℝ) ≠ 0 := by
        intro hzero
        unfold archLift at h
        rw [hzero, zero_mul] at h
        exact not_le.mpr zero_lt_one h
      unfold archLift
      rw [Real.log_mul hcard (by positivity), Real.log_pow,
        Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow, Real.log_pow]
      push_cast
      linarith only [hm]
  have harch : Real.logb 2 archLift ≤ bound := by
    refine le_trans ?_ hc
    apply div_le_div_of_nonneg_right _ h₂.le
    refine le_add_of_nonneg_of_le he ?_
    by_cases h : archLift = 0
    · simp [h]
    exact Real.log_le_log (lt_of_le_of_ne (by unfold archLift; positivity) (Ne.symm h)) (le_max_right _ _)
  refine ⟨harch,hc,?_⟩
  by_cases h : archLift = 0
  · rw [h]; positivity
  have hp : 0 < archLift := lt_of_le_of_ne (by unfold archLift; positivity) (Ne.symm h)
  exact (Real.rpow_logb (by norm_num : (0:ℝ) < 2) (by norm_num) hp).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) harch)

#print axioms oddLiftCost
end Q484.Signed.Direct


