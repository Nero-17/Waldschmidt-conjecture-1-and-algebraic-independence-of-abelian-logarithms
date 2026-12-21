import Q484.Scales.Absorption
namespace Q484.ReceivingFull
open Q484.Scales Filter
set_option maxHeartbeats 2000000

theorem marked_error {p bits d J : ℕ} {H δ P X : ℝ}
    (hp : 1 ≤ (p:ℝ)) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (hbits : (bits:ℝ) ≤ X) (hdeg : (d:ℝ) ≤ X) (hJ : (J:ℝ) ≤ X)
    (hP : 0 ≤ P)
    (hX : X * (Real.log 2 + Real.log (max 1 H) + -Real.log δ + 2 * Real.log p) ≤ P * Real.log 2) :
    let cut := ⌈42*P⌉₊
    let B := (2:ℝ)^bits * (max 1 H)^d / δ^J
    let ε := B * (1/2:ℝ)^(cut+1) * (p:ℝ)^J
    let A := B * (p:ℝ)^J
    max (ε*(p:ℝ)^J) (A*((1/2:ℝ)^(cut+1)*(p:ℝ)^J)) ≤ (2:ℝ)^(-40*P) := by
  intro cut B ε A
  have hp₀ := zero_lt_one.trans_le hp
  have hH : 0 < max 1 H := zero_lt_one.trans_le (le_max_left _ _)
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : ε*(p:ℝ)^J = A*((1/2:ℝ)^(cut+1)*(p:ℝ)^J) := by unfold ε A; ring
  rw [← he, max_self]
  unfold ε B
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow (by norm_num)]
  simp only [Real.log_pow, one_div, Real.log_inv, Nat.cast_add, Nat.cast_one]
  have hc : 42*P ≤ (cut:ℝ) := Nat.le_ceil _
  linarith only [hX, mul_le_mul_of_nonneg_right hbits h₂.le,
    mul_le_mul_of_nonneg_right hdeg (Real.log_nonneg (le_max_left 1 H)),
    mul_le_mul_of_nonneg_right hJ (neg_nonneg.mpr (Real.log_nonpos hd.le hd1)),
    mul_le_mul_of_nonneg_right hJ (Real.log_nonneg hp),
    mul_le_mul_of_nonneg_right hc h₂.le, mul_nonneg hP h₂.le,h₂]

theorem marked_degree {P R b : ℝ} {J : ℕ} (hP : 1 ≤ P) (hR : 180 ≤ R)
    (hb : 1 ≤ b) (hJ : (J:ℝ) ≤ P) :
    let cut := ⌈42*P⌉₊
    J ≤ cut ∧ (cut:ℝ) ≤ P*R ∧ 2*(cut+J)+cut+(cut+J*1) ≤ ⌊P*R^b⌋₊ := by
  intro cut
  have hc : 42*P ≤ (cut:ℝ) := Nat.le_ceil _
  have hc' : (cut:ℝ) < 42*P+1 := Nat.ceil_lt_add_one (by linarith)
  have hPR := mul_le_mul_of_nonneg_left hR (zero_le_one.trans hP)
  refine ⟨?_, by linarith, Nat.le_floor ?_⟩
  · exact_mod_cast (show (J:ℝ) ≤ (cut:ℝ) by linarith)
  · have hr := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ R by linarith) hb
    rw [Real.rpow_one] at hr
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (zero_le_one.trans hP))
    push_cast
    linarith

#print axioms marked_error
#print axioms marked_degree
end Q484.ReceivingFull
