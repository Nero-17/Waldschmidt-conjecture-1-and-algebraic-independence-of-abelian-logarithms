import Q484.HeightFull.TwistPrincipalUnit
import Q484.Mixed.ExpRadius
namespace Q484.Height
open NormedSpace Q484.Mixed
open scoped NNReal ENNReal
variable {p : ℕ} [Fact p.Prime]

theorem twist_radius_inside :
    ∃ r : ℝ, twistRadius p < r ∧ r ≤ 1 ∧ r ^ (p-1) ≤ ‖(p : ℚ_[p])‖ := by
  have hp := (Fact.out : p.Prime).two_le
  rw [Padic.norm_p]
  by_cases h : p = 2
  · subst p
    exact ⟨1/2, by norm_num [twistRadius]⟩
  have hp' : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlt : 1 / (p : ℝ) < 1 := by rw [one_div]; exact inv_lt_one_of_one_lt₀ hp'
  have hz : 0 < 1 / (p : ℝ) := by positivity
  refine ⟨Real.sqrt (1 / p), ?_, Real.sqrt_le_one.mpr hlt.le, ?_⟩
  · simp only [twistRadius,if_neg h]
    exact Real.lt_sqrt_of_sq_lt (by nlinarith)
  · refine (pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hlt.le)
      (show 2 ≤ p-1 by omega)).trans ?_
    rw [Real.sq_sqrt hz.le,one_div]
    
theorem twist_exp_mem (x : ℚ_[p]) (hx : ‖x‖ ≤ twistRadius p) :
    x ∈ Metric.eball (0 : ℚ_[p]) (expSeries ℚ_[p] ℚ_[p]).radius := by
  obtain ⟨r,hr,hr1,hrp⟩ := twist_radius_inside (p := p)
  rw [Metric.mem_eball, edist_zero_right]
  have hs : ‖(p : ℚ_[p])‖ < 1 := by
    rw [Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  refine lt_of_lt_of_le ?_ (expSeries_radius_ge_of_pow Fact.out hs
    (r := ⟨r,((norm_nonneg _).trans hx).trans hr.le⟩) hr1 hrp)
  exact ENNReal.coe_lt_coe.mpr (show ‖x‖₊ < _ from hx.trans_lt hr)

theorem twist_exp_plus (x y : ℚ_[p]) (hx : ‖x‖ ≤ twistRadius p) (hy : ‖y‖ ≤ twistRadius p) :
    exp (x+y) = exp x * exp y :=
  exp_add_of_mem_ball (twist_exp_mem x hx) (twist_exp_mem y hy)

theorem twist_exp_powers (x : ℚ_[p]) (hx : ‖x‖ ≤ twistRadius p) (n : ℕ) :
    exp (n*x) = exp x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,twist_exp_plus _ _ _ hx,ih,pow_succ]
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Padic.norm_natCast_le_one _)).trans hx
#check Isometry.surjective
#check Isometry.surjective_of_compactSpace
#check IsUltrametricDist.norm_add_eq_left_of_norm_lt
#check IsUltrametricDist.norm_sub_eq_left_of_norm_lt
#check Padic.norm_natCast_le_one
end Q484.Height
