import Q484.HeightFull.ChosenTorusOrigin
namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid Filter
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
theorem chosen_hValue_bound (p : ℕ) [hp : Fact p.Prime] (P : PowerSeries K)
    (h0 : constantCoeff P = 0) (hb : ∀ n : ℕ, ‖coeff n P‖ ≤ ((p:ℝ)^4)^n)
    (q : K) (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) :
    ‖hValue P q‖ ≤ ((p:ℝ)^2)⁻¹ := by
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.out.two_le
  have hp1 : 1 < (p:ℝ) := by linarith
  have ht : (p:ℝ)^4 * ‖q‖ ≤ ((p:ℝ)^2)⁻¹ := by
    refine (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ (p:ℝ)^4)).trans ?_
    exact le_of_eq (by field_simp)
  have hs : (p:ℝ)^4 * ‖q‖ < 1 := ht.trans_lt (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp1 (by decide)))
  have hm := hValue_summable (P := P) (A := 1) (B := (p:ℝ)^4)
    (fun n => by simpa using hb n) (by positivity) hs
  unfold hValue
  apply le_of_tendsto hm.of_norm.hasSum.tendsto_sum_nat.norm
  refine Eventually.of_forall fun m => ?_
  induction m with
  | zero => simp; positivity
  | succ n ih =>
    rw [Finset.sum_range_succ]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih ?_)
    by_cases hn : n = 0
    · subst n
      simp [coeff_zero_eq_constantCoeff,h0]
      positivity
    rw [norm_mul,norm_pow]
    refine (mul_le_mul_of_nonneg_right (hb n) (by positivity : 0 ≤ ‖q‖^n)).trans ?_
    rw [← mul_pow]
    exact (pow_le_of_le_one (by positivity) hs.le hn).trans ht

theorem chosen_hJet_bound (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (x : ℕ → K) (b : K)
    (hx : ∀ n, ‖x n‖ ≤ ((p:ℝ)^3)^(n+1)) (hb : ‖b‖ ≤ (p:ℝ)^3)
    (q : K) (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) :
    ‖hValue (hJetKernel x b) q‖ ≤ ((p:ℝ)^2)⁻¹ := by
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_lt.le
  have hp0 : 0 < (p:ℝ) := zero_lt_one.trans_le hp1
  have hp3 : 1 ≤ (p:ℝ)^3 := one_le_pow₀ hp1
  have hk : ∀ n, ‖coeff n (hJetKernel x b)‖ ≤ ((p:ℝ)^4)^n := by
    intro n
    rw [hJetKernel, coeff_mk]
    match n with
    | 0 => simp
    | 1 =>
      simp only [norm_neg, pow_one]
      exact hb.trans (pow_le_pow_right₀ hp1 (by decide : 3 ≤ 4))
    | m+2 =>
      have h := hJet_div_bound (x m) (m+2) 0 hp3
        ((hx m).trans (pow_le_pow_right₀ hp3 (by omega))) (inv_pos.mpr hp0) (hJet_factorial p K)
      rw [div_inv_eq_mul, ← pow_succ] at h
      simpa using h
  exact chosen_hValue_bound p _ (hJetKernel_zero x b) hk q hq

#print axioms chosen_hJet_bound
end Q484.HeightDisk
