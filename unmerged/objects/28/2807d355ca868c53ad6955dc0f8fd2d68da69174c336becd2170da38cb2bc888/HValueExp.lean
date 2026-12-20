import Q484.HeightFull.HValueExpSum
import Q484.HeightDisk.TranslatedDisk
namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
noncomputable section
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option maxHeartbeats 2500000
theorem hValue_exp (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (P : PowerSeries K) (h0 : constantCoeff P = 0)
    (hb : ∀ n : ℕ, ‖coeff n P‖ ≤ ((p:ℝ)^4)^n)
    (q : K) (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) :
    hValue (hExpSeries P) q = NormedSpace.exp (hValue P q) := by
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.out.two_le
  have hp1 : 1 < (p:ℝ) := by linarith
  have hp0 : 0 < (p:ℝ) := by linarith
  have hq4 : (p:ℝ)^4 * ‖q‖ < 1 := by
    refine (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ (p:ℝ)^4)).trans_lt ?_
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    exact pow_lt_pow_right₀ hp1 (by decide)
  have hv (k : ℕ) : hValue (P^k) q = hValue P q ^ k := by
    induction k with
    | zero => rw [pow_zero,pow_zero,hValue_one]
    | succ k ih =>
      rw [pow_succ,hValue_mul (hValue_summable (A:=1)
        (fun n => by simpa using hSeries_pow_bound hb (by positivity) k n) (by positivity) hq4)
        (hValue_summable (A:=1) (fun n => by simpa using hb n) (by positivity) hq4),ih,pow_succ]
  let f := fun n k : ℕ => coeff n (P^k) * q^n / (k.factorial : K)
  have trunc (n k : ℕ) (h : ¬ k ≤ n) : f n k = 0 := by
    obtain ⟨u,hu⟩ := X_dvd_iff.mpr h0
    simp [f,hu,mul_pow,coeff_X_pow_mul',h]
  have hs : Summable (Function.uncurry f) := by
    have g := (summable_geometric_of_lt_one (show (0:ℝ) ≤ 3/4 by norm_num) (by norm_num))
    apply Summable.of_norm_bounded (summable_mul_of_summable_norm g.norm g.norm)
    rintro ⟨n,k⟩
    change ‖f n k‖ ≤ ((3:ℝ)/4)^n * ((3:ℝ)/4)^k
    by_cases hk : k ≤ n
    · unfold f
      rw [norm_div,norm_mul,norm_pow]
      refine (div_le_div_of_nonneg_right (mul_le_mul (hSeries_pow_bound hb (by positivity) k n)
        (pow_le_pow_left₀ (norm_nonneg _) hq n) (by positivity) (by positivity)) (norm_nonneg _)).trans ?_
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < ((p:ℝ)⁻¹)^n)
        ((pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hp1.le) hk).trans
          (hJet_factorial p K k))).trans ?_
      rw [← mul_pow,← div_pow]
      calc
        _ ≤ ((3:ℝ)/4 * (3/4)) ^ n := by
          apply pow_le_pow_left₀ (by positivity)
          rw [show (p:ℝ)^4 * ((p:ℝ)^6)⁻¹ / (p:ℝ)⁻¹ = (p:ℝ)⁻¹ by field_simp]
          exact (inv_anti₀ (by norm_num : (0:ℝ) < 2) hp2).trans (by norm_num)
        _ ≤ _ := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk) (by positivity)
    · rw [trunc _ _ hk,norm_zero]
      positivity
  rw [← (hValue_exp_hasSum p P h0 hb q hq).tsum_eq]
  calc
    _ = ∑' n, ∑' k, f n k := by
      unfold hValue
      apply tsum_congr
      intro n
      rw [tsum_eq_sum (s := Finset.range (n+1)) (fun k h => trunc n k (by simpa using h)),
        hExpSeries_coeff h0, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [div_mul_eq_mul_div]
    _ = ∑' k, ∑' n, f n k := hs.tsum_comm.symm
    _ = _ := by
      apply tsum_congr
      intro k
      rw [← hv]
      unfold f hValue
      rw [tsum_div_const]
#print axioms hValue_exp
end
end Q484.HeightDisk
