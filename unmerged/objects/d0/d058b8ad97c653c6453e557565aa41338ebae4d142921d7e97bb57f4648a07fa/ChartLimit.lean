import Q484.HeightFull.ChartFibre
import Q484.Mixed.ExpClosure
import Q484.Signed.SigmaUpperLog

namespace Q484.HeightGrid
open Q484.Height Q484.Mixed Q484.Signed Filter Topology NormedSpace
noncomputable section
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]

/-- Regularize the torus parameter at the origin by multiplying y by z/s.
The derivative of sigma(z)/z at zero vanishes in the odd normalization. -/
theorem regularized_fibre_limit (S U : K → K) (q z chi w : K)
    (hS : HasDerivAt S (chi * S q) q) (hq : S q ≠ 0)
    (hU : HasDerivAt U 0 0) (hu : U 0 = 1)
    (hw : ‖w‖ₑ < (expSeries K K).radius) :
    Tendsto (fun n : ℕ =>
      ((exp w) ^ (p ^ n : ℕ) * (S ((p : K)^n * z + q) / (U ((p : K)^n * z) * S q)) - 1) /
      (p : K)^n) atTop (𝓝 (w + chi * z)) := by
  letI : IsUltrametricDist K := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  have hn : ‖(p : K)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K) p,norm_algebraMap']
    exact Padic.norm_p_lt_one
  have ht : Tendsto (fun n : ℕ => (p : K)^n) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn,
      Eventually.of_forall fun n => pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero)⟩
  let f := fun a : K => S (a*z+q) / (U (a*z)*S q)
  have hf : f 0 = 1 := by simp [f,hu,hq]
  have hz : HasDerivAt (fun a : K => a*z) z 0 := by
    simpa using (hasDerivAt_id' (0:K)).mul_const z
  have hd : HasDerivAt f (chi*z) 0 := by
    have ds : HasDerivAt S (chi * S q) (0*z+q) := by simpa using hS
    have du : HasDerivAt U 0 (0*z) := by simpa using hU
    have H := (ds.comp (0:K) (hz.add_const q)).div
      ((du.comp (0:K) hz).mul_const (S q)) (by simp [hu,hq])
    convert H using 1
    · rfl
    simp [hu]
    <;> field_simp
    <;> ring
  have lim := (exp_power_limit hp.out hn hw).mul
    (hd.continuousAt.tendsto.comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn))
  rw [hf,mul_one] at lim
  refine (lim.add (hd.tendsto_slope.comp ht)).congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply,slope_def_module,hf,sub_zero,smul_eq_mul,div_eq_mul_inv]
  unfold f
  simp only [div_eq_mul_inv]
  ring

end
end Q484.HeightGrid

