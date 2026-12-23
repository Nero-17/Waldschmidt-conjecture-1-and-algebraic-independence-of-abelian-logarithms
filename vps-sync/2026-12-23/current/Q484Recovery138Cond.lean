import Q484.QuantFull.MeasureScaling
namespace Q484.Quant
open MvPolynomial

theorem recovery138_height {ι : Type*} (f g : MvPolynomial ι ℤ)
    {c r : ℕ} (hc : 0 < c) {H D : ℝ} (hH : 2 ≤ H) (hD : 0 < D)
    (hcoeff : ∀ e, |(f.coeff e : ℝ)| ≤ H)
    (weight : ∀ e, g.coeff e = f.coeff e * (c : ℤ) ^ (r - ∑ i ∈ e.support, e i)) :
    (∀ e, |(g.coeff e : ℝ)| ≤ (c:ℝ)^r * H) ∧
    Real.log ((c:ℝ)^r * H) ^ D ≤
      (1 + r * Real.log c / Real.log 2) ^ D * Real.log H ^ D := by
  have h1 : 1 ≤ (c:ℝ) := by exact_mod_cast hc
  have hr : 1 ≤ (c:ℝ)^r := one_le_pow₀ h1
  have hp : 0 < H := by linarith
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · intro e
    rw [weight,mul_comm ((c:ℝ)^r)]
    simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast,abs_mul,abs_pow,Nat.abs_cast]
    exact mul_le_mul (hcoeff e) (pow_le_pow_right₀ h1 (Nat.sub_le _ _)) (by positivity) hp.le
  · rw [← Real.log_pow, ← Real.mul_rpow
      (add_nonneg zero_le_one (div_nonneg (Real.log_nonneg hr) ht.le))
      (Real.log_nonneg (by linarith : 1 ≤ H))]
    apply Real.rpow_le_rpow (Real.log_nonneg (one_le_mul_of_one_le_of_one_le hr (by linarith))) _ hD.le
    rw [Real.log_mul (by positivity) hp.ne',add_mul,one_mul,add_comm (Real.log H)]
    apply add_le_add _ le_rfl
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ ht).mpr (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by norm_num) hH) (Real.log_nonneg hr))

theorem recovery138_measure {ι M : Type} [NormedField M] [IsUltrametricDist M]
    {z : ι → M} {r c : ℕ} {D : ℝ} (hc : 0 < c) (hD : 0 < D)
    (h : IntegralMeasure (fun i => (c : M) * z i) r D) : IntegralMeasure z r D :=
  IntegralMeasure.of_nat_mul hc hD h
end Q484.Quant
