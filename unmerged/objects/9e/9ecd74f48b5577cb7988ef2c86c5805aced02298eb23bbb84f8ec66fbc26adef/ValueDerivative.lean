import Q484.Local.FlowBall
import Q484.HeightDisk.ValueRing
import Q484.HeightDisk.UnitOps

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]

theorem UnitBound.hasDerivAt {p : ℝ} {P : PowerSeries K} {q : K}
    (h : UnitBound (p^2) P) (hp : 1 < p) (hq : ‖q‖ ≤ (p^6)⁻¹) :
    HasDerivAt (hValue P) (hValue (derivative P) q) q := by
  have hpos : 0 < p := by linarith
  have hrad : 0 < (p^2)⁻¹ := by positivity
  have hs := Q484.Local.flowBall (fun n => coeff n P) (M := 1) hrad (fun n => by
    refine (mul_le_mul_of_nonneg_right (h.2 n) (by positivity : 0 ≤ ((p^2)⁻¹)^n)).trans ?_
    rw [← mul_pow, mul_inv_cancel₀ (by positivity : p^2 ≠ 0), one_pow])
  have hm : q ∈ Metric.eball (0 : K) (ENNReal.ofReal ((p^2)⁻¹)) := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    exact (ENNReal.ofReal_lt_ofReal_iff hrad).mpr
      (hq.trans_lt (inv_strictAnti₀ (by positivity : 0 < p^2)
        (pow_lt_pow_right₀ hp (by decide : 2 < 6))))
  have hd := (hs.analyticAt_of_mem hm).differentiableAt.hasDerivAt
  have ht := (ContinuousLinearMap.apply K K (1 : K)).hasSum (hs.fderiv.hasSum hm)
  have hs' : HasSum (fun n => coeff n (derivative P) * q ^ n) (deriv (hValue P) q) := by
    rw [zero_add] at ht
    apply ht.congr_fun
    intro n
    simp only [FormalMultilinearSeries.apply_eq_pow_smul_coeff, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.smul_apply, FormalMultilinearSeries.derivSeries_coeff_one,
      FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, nsmul_eq_mul, coeff_derivative,
      Nat.cast_add_one]
    ring
  rw [show hValue (derivative P) q = _ from hs'.tsum_eq]
  exact hd
end Q484.HeightDisk
