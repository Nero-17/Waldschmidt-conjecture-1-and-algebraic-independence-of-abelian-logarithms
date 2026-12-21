import Q484.HeightDisk.UnitOps
import Q484.HeightDisk.SigmaExp
import Q484.HeightGrid.HJet

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K]
set_option maxHeartbeats 900000

theorem kernel_unit (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (x : ℕ → K) (b : K) (S : PowerSeries K)
    (hx : ∀ n, ‖x n‖ ≤ ((p:ℝ)^3)^(n+1)) (hb : ‖b‖ ≤ (p:ℝ)^3)
    (hs : UnitBound ((p:ℝ)^3) S) :
    UnitBound ((p:ℝ)^5) (S * hExpSeries (hJetKernel x b)) := by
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
  have he : UnitBound ((p:ℝ)^5) (hExpSeries (hJetKernel x b)) := by
    rw [show (p:ℝ)^5 = (p:ℝ)^4*p by ring]
    exact sigmaExp_bound p _ _ (one_le_pow₀ hp1) (hJetKernel_zero x b) hk
  exact (hs.mono hp3 (pow_le_pow_right₀ hp1 (by decide : 3 ≤ 5))).mul he (one_le_pow₀ hp1)

#print axioms kernel_unit
end Q484.HeightDisk
