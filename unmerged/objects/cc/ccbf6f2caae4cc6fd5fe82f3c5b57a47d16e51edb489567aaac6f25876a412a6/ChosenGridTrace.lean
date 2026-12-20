import Q484.HeightGrid.OrbitStation
namespace Q484.HeightGrid
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
theorem chosen_grid_trace_error {u t q : ℕ} {W R D card : ℝ}
    (hu : 2 ≤ u) (ht : t = u^100) (hc : card ≤ (2:ℝ)^D)
    (hq : D + W*R*t + (u:ℝ)^399 + 1 ≤ q) :
    let a := (t : ℝ) * ((2 : ℝ)^((u : ℝ)+1))^(t-1) * (2 : ℝ)^((u : ℝ)-(u : ℝ)^400)
    let b := card * (2:ℝ)^(-(q:ℤ)) * ((2:ℝ)^(W*R))^t
    a ≤ (2:ℝ)^(-((u:ℝ)^399)-1) ∧ b ≤ (2:ℝ)^(-((u:ℝ)^399)-1) ∧
      a + b ≤ (2:ℝ)^(-((u:ℝ)^399)) := by
  intro a b
  have hu' : 2 ≤ (u:ℝ) := by exact_mod_cast hu
  have hu1 : 1 ≤ (u:ℝ) := by linarith
  have ht' : (t:ℝ) = (u:ℝ)^100 := by simp [ht]
  have ht1 : 1 ≤ (t:ℝ) := by rw [ht']; exact one_le_pow₀ hu1
  have h₀ : (t:ℝ) ≤ (2:ℝ)^(t:ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast (Nat.lt_two_pow_self (n := t)).le
  have h₁ : 5 * ((u:ℝ)*t) ≤ (u:ℝ)^399 := by
    rw [ht',← pow_succ']
    calc
      _ ≤ (u:ℝ)^3 * (u:ℝ)^101 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact le_trans (by norm_num : (5:ℝ) ≤ 2^3) (pow_le_pow_left₀ (by norm_num) hu' _)
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ hu1 (by decide)
  have h₂ : 2 * (u:ℝ)^399 ≤ (u:ℝ)^400 := by
    rw [show 400 = 399+1 by decide,pow_succ' (u:ℝ) 399]
    exact mul_le_mul_of_nonneg_right hu' (by positivity)
  have ha : a ≤ (2:ℝ)^(-((u:ℝ)^399)-1) := by
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀
      (by positivity : 0 ≤ ((2 : ℝ)^((u : ℝ)+1))^(t-1)))
        (by positivity : 0 ≤ (2 : ℝ)^((u : ℝ)-(u : ℝ)^400)))
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0:ℝ) < 2), ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hsub : ((t-1:ℕ):ℝ) ≤ t := by exact_mod_cast Nat.sub_le t 1
    have hm := mul_le_mul_of_nonneg_left hsub (show 0 ≤ (u:ℝ)+1 by positivity)
    have h₃ := le_mul_of_one_le_left (show 0 ≤ (t:ℝ) by positivity) hu1
    have h₄ := le_mul_of_one_le_right (show 0 ≤ (u:ℝ) by positivity) ht1
    linarith only [h₁,h₂,hm,h₃,h₄,ht1]
  have hb : b ≤ (2:ℝ)^(-((u:ℝ)^399)-1) := by
    unfold b
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity))
    rw [← Real.rpow_intCast, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0:ℝ) < 2), ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith only [hq]
  refine ⟨ha,hb,(add_le_add ha hb).trans ?_⟩
  rw [Real.rpow_sub_one (by norm_num : (2:ℝ) ≠ 0)]
  linarith
#print axioms chosen_grid_trace_error
end Q484.HeightGrid
