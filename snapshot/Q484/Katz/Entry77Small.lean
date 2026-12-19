import Q484.Crystal.TraceTransportRamified

namespace Q484.Katz
open Q484.Crystal Filter Topology

theorem entry77Small {K : Type*} [NormedField K] [IsUltrametricDist K]
    (p c : K) (hp : p ≠ 0) (hp1 : ‖p‖ < 1) (slope : Fin 5 → K) :
    ∃ n : ℕ, ∃ d : Fin 5 → traceTransportBall K,
      (∀ j, (d j : K) = p^n * slope j) ∧
      ∀ᶠ t in 𝓝 c, ∃ u : traceTransportBall K, ‖(u : K)‖ < 1 ∧ c+p^n*(u : K) = t := by
  have hall : ∀ᶠ n : ℕ in atTop, ∀ j, ‖p^n * slope j‖ < 1 := by
    apply eventually_all.mpr
    intro j
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg p) hp1).mul_const
      ‖slope j‖
    rw [zero_mul] at h
    simpa only [norm_mul, norm_pow] using h.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨n, hn⟩ := hall.exists
  refine ⟨n, fun j => ⟨p^n * slope j, (hn j).le⟩, fun _ => rfl, ?_⟩
  have hpn := pow_ne_zero n hp
  filter_upwards [Metric.ball_mem_nhds c (norm_pos_iff.mpr hpn)] with t ht
  have hu : ‖(t-c)/p^n‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hpn), ← dist_eq_norm]
    exact ht
  refine ⟨⟨(t-c)/p^n, hu.le⟩, hu, ?_⟩
  change c + p^n * ((t-c)/p^n) = t
  rw [mul_div_cancel₀ _ hpn, add_sub_cancel]

#print axioms entry77Small
end Q484.Katz
