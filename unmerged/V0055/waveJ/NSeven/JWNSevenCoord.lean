import JVNSevenCoord

open Filter Topology
namespace Q484.AddGauss

variable {K E : Type*} [NontriviallyNormedField K] [NormedAddCommGroup E]
  [NormedSpace K E] [IsUltrametricDist E]

theorem n7_pair_remainder_limit (a : ℕ → E) (x y b : E) (C : ℝ)
    (start : a 0 = x - y) (lim : Tendsto a atTop (𝓝 b))
    (step : ∀ n, ‖a (n+1) - a n‖ ≤ C * max ‖x‖ ‖y‖ * ‖x - y‖) :
    ‖b - (x - y)‖ ≤ C * max ‖x‖ ‖y‖ * ‖x - y‖ := by
  apply le_of_tendsto (lim.sub (tendsto_const_nhds :
    Tendsto (fun _ : ℕ => x - y) atTop (𝓝 (x - y)))).norm
  refine Eventually.of_forall fun n => ?_
  change ‖a n - (x - y)‖ ≤ _
  induction n with
  | zero =>
    rw [start, sub_self, norm_zero]
    exact (norm_nonneg _).trans (step 0)
  | succ n ih =>
    rw [← sub_add_sub_cancel (a (n+1)) (a n) (x - y)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (step n) ih)

theorem n7_normalized_pair_strict_deriv
    (q : K) (u : ℕ → E → E) (g : E → E) (C : ℝ)
    (start : ∀ᶠ x in 𝓝 (0 : E), u 0 x = x)
    (lim : ∀ᶠ x in 𝓝 (0 : E),
      Tendsto (fun n : ℕ => (q ^ n)⁻¹ • u n x) atTop (𝓝 (g x)))
    (step : ∀ᶠ p in 𝓝 ((0 : E), (0 : E)), ∀ n : ℕ,
      ‖(q ^ (n+1))⁻¹ • (u (n+1) p.1 - u (n+1) p.2) -
        (q ^ n)⁻¹ • (u n p.1 - u n p.2)‖ ≤
        C * max ‖p.1‖ ‖p.2‖ * ‖p.1 - p.2‖) :
    HasStrictFDerivAt g (ContinuousLinearMap.id K E) 0 := by
  apply n7_strict_deriv_of_pair_bound g C
  have hx := continuous_fst.tendsto ((0 : E), (0 : E))
  have hy := continuous_snd.tendsto ((0 : E), (0 : E))
  filter_upwards [step, hx.eventually start, hy.eventually start,
    hx.eventually lim, hy.eventually lim] with p hs sx sy lx ly
  apply n7_pair_remainder_limit
    (fun n : ℕ => (q ^ n)⁻¹ • (u n p.1 - u n p.2)) p.1 p.2 (g p.1 - g p.2) C
  · simp only [pow_zero, inv_one, one_smul, sx, sy]
  · simpa only [smul_sub] using lx.sub ly
  · exact hs

end Q484.AddGauss
