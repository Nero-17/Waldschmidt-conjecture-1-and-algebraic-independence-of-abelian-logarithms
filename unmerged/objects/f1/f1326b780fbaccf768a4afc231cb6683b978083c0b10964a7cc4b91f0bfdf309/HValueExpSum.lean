import Q484.HeightFull.FrameExp

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid Filter
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

theorem hValue_exp_bound (p : ℕ) [hp : Fact p.Prime] (P : PowerSeries K)
    (h0 : constantCoeff P = 0) (hb : ∀ n : ℕ, ‖coeff n P‖ ≤ ((p:ℝ)^4)^n)
    (q : K) (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) :
    ‖hValue P q‖ ≤ (p:ℝ)⁻¹ / 2 := by
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.out.two_le
  have hp1 : 1 < (p:ℝ) := by linarith
  have ht : (p:ℝ)^4 * ‖q‖ ≤ (p:ℝ)⁻¹ / 2 := by
    refine (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ (p:ℝ)^4)).trans ?_
    rw [show (p:ℝ)⁻¹ / 2 = 1 / ((p:ℝ)*2) by rw [one_div,mul_inv,div_eq_mul_inv],← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hp2 (by positivity : 0 ≤ (p:ℝ)^5)]
  have hs : (p:ℝ)^4 * ‖q‖ < 1 := ht.trans_lt (by linarith [inv_lt_one_of_one_lt₀ hp1])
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

theorem hValue_exp_hasSum (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (P : PowerSeries K) (h0 : constantCoeff P = 0)
    (hb : ∀ n : ℕ, ‖coeff n P‖ ≤ ((p:ℝ)^4)^n)
    (q : K) (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) :
    HasSum (fun k : ℕ => hValue P q ^ k / (k.factorial : K)) (NormedSpace.exp (hValue P q)) := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hnorm : ‖(p:K)‖ = (p:ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] K) p,norm_algebraMap',Padic.norm_p]
  letI : NontriviallyNormedField K :=
    { ‹NormedField K› with non_trivial := ⟨(p:K)⁻¹,by rw [norm_inv,hnorm,inv_inv]; exact hp1⟩ }
  have hr := inv_lt_one_of_one_lt₀ hp1
  have hpow : ((p:ℝ)⁻¹)^(p-1) ≤ ‖(p:K)‖ := by
    rw [hnorm]
    exact pow_le_of_le_one (by positivity) hr.le (Nat.sub_ne_zero_of_lt hp.out.one_lt)
  exact (Q484.Mixed.exp_hasSum_half hp.out (hnorm.trans_lt hr)
    (by positivity) hr.le hpow (hValue_exp_bound p P h0 hb q hq)).1

#print axioms hValue_exp_hasSum
end Q484.HeightDisk
