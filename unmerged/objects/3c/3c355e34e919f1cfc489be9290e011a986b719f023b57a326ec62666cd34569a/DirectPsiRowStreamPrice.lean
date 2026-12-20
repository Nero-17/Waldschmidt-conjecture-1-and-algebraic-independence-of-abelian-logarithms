import Q484.SignedFull.DirectPsiRowM

namespace Q484.Signed.Direct
open Filter Q484.Scales
set_option maxHeartbeats 1800000

theorem psiRowStreamPrice {m Δ : ℕ → ℕ} (scale : PaperScale m Δ)
    (b a : ℕ) {α α₁ C₁ : ℝ} (hα : 0 ≤ α) (hα₁ : α < α₁) (hc : 1 ≤ C₁) :
    ∀ᶠ i in atTop,
    let R := smoothR (m i)
    let P := precision α (m i) (Δ i)
    let cut := ⌈C₁*P⌉₊
    let A := P*R^(b+14)
    let price := A*R^(b+11)*R^70
    let M := (m i:ℝ)*R^(b+a+271)
    ∀ J : ℕ, (J:ℝ) ≤ (m i:ℝ)*R^(b+41) →
      M + 2*price + ((cut+J:ℕ):ℝ)*R^2 ≤ precision α₁ (m i) (Δ i) := by
  let k := b+b+a+271
  filter_upwards [scale.m_top.eventually (eventually_ge_atTop 1),
    scale.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop (C₁+5)),
    (scale.R_D ((k+1:ℕ):ℝ) (show 0 < 2*α₁-2*α by linarith)).def
      (show (0:ℝ) < 1 by norm_num)] with i hm hD hr he
  intro R P cut A price M J hj
  change C₁+5 ≤ R at hr
  have hr1 : 1 ≤ R := by linarith
  have hr0 : 0 < R := by linarith
  have hd : (1:ℝ) ≤ Δ i := by exact_mod_cast hD
  have hd0 : (0:ℝ) < Δ i := by linarith
  have hp : (m i:ℝ) ≤ P := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Real.one_le_rpow hd (by positivity))
  have hp1 : 1 ≤ P := (show (1:ℝ) ≤ m i by exact_mod_cast hm).trans hp
  have bound (j : ℕ) (hj : j ≤ k) : (m i:ℝ)*R^j ≤ P*R^k :=
    mul_le_mul hp (pow_le_pow_right₀ hr1 hj) (by positivity) (by positivity)
  have hm' : M ≤ P*R^k := bound _ (by unfold k; omega)
  have ht : price ≤ P*R^k := by
    unfold price A
    rw [mul_assoc,← pow_add,mul_assoc,← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 (by unfold k; omega)) (by positivity)
  have hj' : (J:ℝ)*R^2 ≤ P*R^k := by
    refine (mul_le_mul_of_nonneg_right hj (sq_nonneg _)).trans ?_
    rw [mul_assoc,← pow_add]
    exact bound _ (by unfold k; omega)
  have hcut : (cut:ℝ)*R^2 ≤ (C₁+1)*(P*R^k) := by
    have h : (cut:ℝ) ≤ (C₁+1)*P := by
      unfold cut
      linarith [Nat.ceil_lt_add_one (show 0 ≤ C₁*P by positivity)]
    rw [← mul_assoc]
    exact mul_le_mul h (pow_le_pow_right₀ hr1 (by unfold k; omega)) (by positivity) (by positivity)
  have hh : R^(k+1) ≤ (Δ i:ℝ)^(2*α₁-2*α) := by
    simpa only [Real.rpow_natCast,Real.norm_eq_abs,one_mul,abs_of_nonneg
      (pow_nonneg (smoothR_pos (m i)).le (k+1)),abs_of_nonneg (Real.rpow_nonneg hd0.le _)] using he
  calc
    _ ≤ (C₁+5)*(P*R^k) := by push_cast; linarith only [hm',ht,hj',hcut]
    _ ≤ R*(P*R^k) := mul_le_mul_of_nonneg_right hr (by positivity)
    _ = P*R^(k+1) := by rw [pow_succ R k]; ring
    _ ≤ P*(Δ i:ℝ)^(2*α₁-2*α) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by
      unfold P precision
      rw [mul_assoc,← Real.rpow_add hd0,show 2*α+(2*α₁-2*α) = 2*α₁ by ring]

#print axioms psiRowStreamPrice
end Q484.Signed.Direct
