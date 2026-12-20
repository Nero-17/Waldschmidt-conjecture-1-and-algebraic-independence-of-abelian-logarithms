import Q484.HeightGrid.HValue

namespace Q484.HeightDisk
open Q484.HeightGrid
variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]

/-- On the common disk in §6 the positive-degree tail is strictly smaller
than the unit constant term, even after the exponential coefficient loss. -/
theorem smallUnit_hasSum {p : ℝ} (hp : 2 ≤ p) (S : PowerSeries K)
    (h0 : PowerSeries.coeff 0 S = 1)
    (hb : ∀ n : ℕ, ‖PowerSeries.coeff n S‖ ≤ (p^5)^n)
    {q : K} (hq : ‖q‖ ≤ (p^6)⁻¹) :
    ∃ u : K, HasSum (fun n : ℕ => PowerSeries.coeff n S * q^n) u ∧ ‖u‖ = 1 := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hr : p^5 * ‖q‖ < 1 := by
    calc
      _ ≤ p^5 * (p^6)⁻¹ := mul_le_mul_of_nonneg_left hq (by positivity)
      _ = p⁻¹ := by field_simp
      _ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hs := hValue_summable (P := S) (A := 1) (B := p^5)
    (fun n => by simpa using hb n) (by positivity) hr
  refine ⟨hValue S q, hs.of_norm.hasSum, ?_⟩
  have ht : ‖∑' n : ℕ, S.coeff (n+1) * q^(n+1)‖ ≤ p^5 * ‖q‖ := by
    apply IsUltrametricDist.norm_tsum_le_of_forall_le
    intro n
    rw [norm_mul, norm_pow]
    refine (mul_le_mul_of_nonneg_right (hb (n+1)) (by positivity : 0 ≤ ‖q‖^(n+1))).trans ?_
    rw [← mul_pow, pow_succ]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) hr.le)
  have hn : ‖∑' n : ℕ, S.coeff (n+1) * q^(n+1)‖ < ‖(1 : K)‖ := by
    rw [norm_one]
    exact ht.trans_lt hr
  unfold hValue
  rw [hs.of_norm.tsum_eq_zero_add, h0, pow_zero, mul_one,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hn.ne', max_eq_left hn.le, norm_one]

theorem smallUnit_hValue {p : ℝ} (hp : 2 ≤ p) (S : PowerSeries K)
    (h0 : PowerSeries.coeff 0 S = 1)
    (hb : ∀ n : ℕ, ‖PowerSeries.coeff n S‖ ≤ (p^5)^n)
    {q : K} (hq : ‖q‖ ≤ (p^6)⁻¹) : ‖hValue S q‖ = 1 := by
  obtain ⟨u, hu, h⟩ := smallUnit_hasSum hp S h0 hb hq
  unfold hValue
  rw [hu.tsum_eq, h]

theorem smallLog_hasSum {p : ℝ} (hp : 2 ≤ p) (S : PowerSeries K)
    (h0 : PowerSeries.coeff 0 S = 0)
    (hb : ∀ n : ℕ, ‖PowerSeries.coeff n S‖ ≤ (p^5)^n)
    {q : K} (hq : ‖q‖ ≤ (p^6)⁻¹) :
    ∃ u : K, HasSum (fun n : ℕ => PowerSeries.coeff n S * q^n) u ∧ ‖u‖ ≤ 1 := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hr : p^5 * ‖q‖ < 1 := by
    calc
      _ ≤ p^5 * (p^6)⁻¹ := mul_le_mul_of_nonneg_left hq (by positivity)
      _ = p⁻¹ := by field_simp
      _ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hs := hValue_summable (P := S) (A := 1) (B := p^5)
    (fun n => by simpa using hb n) (by positivity) hr
  refine ⟨hValue S q, hs.of_norm.hasSum, ?_⟩
  unfold hValue
  rw [hs.of_norm.tsum_eq_zero_add, h0, zero_mul, zero_add]
  apply IsUltrametricDist.norm_tsum_le_of_forall_le
  intro n
  rw [norm_mul, norm_pow]
  refine (mul_le_mul_of_nonneg_right (hb (n+1)) (by positivity : 0 ≤ ‖q‖^(n+1))).trans ?_
  rw [← mul_pow]
  exact pow_le_one₀ (by positivity) hr.le

end Q484.HeightDisk

