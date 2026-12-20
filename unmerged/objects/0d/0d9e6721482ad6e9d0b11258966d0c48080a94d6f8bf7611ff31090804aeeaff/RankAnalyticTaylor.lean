import Q484.Signed.SigmaProduct

namespace Q484.Height
open PowerSeries Q484.Signed Filter Topology

private theorem rankTaylorLocal {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    {S : PowerSeries ℂ} (hs : ∀ n, coeff n S = iteratedDeriv n f 0 / n.factorial) :
    ∀ᶠ z in 𝓝 (0 : ℂ), SeriesValue z S (f z) := by
  have hd : ∀ᶠ w in 𝓝 (0 : ℂ), DifferentiableAt ℂ f w :=
    hf.eventually_analyticAt.mono fun _ h => h.differentiableAt
  obtain ⟨r,hr,hrd⟩ := Metric.eventually_nhds_iff_ball.mp hd
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with z hz
  have h := Complex.hasSum_taylorSeries_on_ball
    (show DifferentiableOn ℂ f (Metric.ball 0 r) from
      fun w hw => (hrd w hw).differentiableWithinAt) hz
  have ht : HasSum (fun n => coeff n S * z ^ n) (f z) := by
    simpa only [hs, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
  exact ⟨ht,ht.summable.norm⟩

theorem rank_analytic_taylor (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) :
    ∃ g : PowerSeries ℂ, ∀ᶠ z in 𝓝 (0 : ℂ),
      SeriesValue z g (f z) ∧ SeriesValue z (derivative g) (deriv f z) := by
  let g : PowerSeries ℂ := PowerSeries.mk fun n => iteratedDeriv n f 0 / n.factorial
  have hs (n : ℕ) : coeff n g = iteratedDeriv n f 0 / n.factorial := by simp only [g,coeff_mk]
  refine ⟨g,(rankTaylorLocal hf hs).and (rankTaylorLocal hf.deriv ?_)⟩
  intro n
  rw [coeff_derivative,hs,iteratedDeriv_succ',Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one]
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp

#print axioms rank_analytic_taylor
end Q484.Height
