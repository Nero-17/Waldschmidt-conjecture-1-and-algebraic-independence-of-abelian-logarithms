import Q484.Scales.Simultaneous

namespace Q484.JointCrystal
open Filter Q484.Scales

theorem manyDyadicNodes {k : ℕ} (hk : 2 ≤ k) :
    ∀ᶠ m : ℕ in atTop,
    let U := auxU k m
    ∀ {bits d₀ e₀ L₀ : ℕ}, bits ≤ U → d₀ ≤ m^e₀ → e₀+1 ≤ L₀ →
      U^100*((bits+2)*(k*(3*2^k)*d₀))+1 ≤ m^L₀ := by
  have hs := exp_little (F := fun m => (auxU k m : ℝ)) (G := fun m => (m:ℝ))
    ((U_pos k).mono fun _ h => Nat.cast_pos.mpr h) tendsto_natCast_atTop_atTop
    ((U_log k).trans smooth_log_nat) ((104:ℕ):ℝ) zero_lt_one
  filter_upwards [hs.def zero_lt_one, eventually_ge_atTop 1,
    (U_top (by omega : 0 < k)).eventually (eventually_ge_atTop (k*(3*2^k)+2))]
    with m hm hm₁ hU
  intro U bits d₀ e₀ L₀ hb hd he
  change k*(3*2^k)+2 ≤ U at hU
  have hu : 2 ≤ U := by omega
  have hcap : U^104 ≤ m := by
    have hreal : (U:ℝ)^104 ≤ (m:ℝ) := by
      simpa only [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : (0:ℝ) ≤ (U:ℝ)^104), Nat.abs_cast, one_mul, U] using hm
    exact_mod_cast hreal
  have hx : bits+2 ≤ U^2 := by nlinarith
  have hlo : U^103 < m := lt_of_lt_of_le (pow_lt_pow_right₀ hu (by decide : 103 < 104)) hcap
  have hmul : U^100*((bits+2)*(k*(3*2^k)*d₀)) ≤ U^103*m^e₀ := by
    calc
      _ ≤ U^100*(U^2*(U*m^e₀)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hx (Nat.mul_le_mul (by omega) hd))
      _ = U^103*m^e₀ := by ring
  apply Nat.succ_le_of_lt
  refine lt_of_le_of_lt hmul (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlo
    (pow_pos hm₁ e₀)) ?_)
  rw [← pow_succ']
  exact Nat.pow_le_pow_right hm₁ he

#print axioms manyDyadicNodes
end Q484.JointCrystal
