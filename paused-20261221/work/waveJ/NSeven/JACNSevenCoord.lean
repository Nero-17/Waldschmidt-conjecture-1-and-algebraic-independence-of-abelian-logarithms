import JABNSevenCoord
open Filter Topology
namespace Q484.AddGauss

theorem jacNSeven_basis_closed_inverse
    {L V W : Type*} [NontriviallyNormedField L]
    [NormedAddCommGroup V] [NormedSpace L V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace L W]
    {g e : V → V} (hg0 : g 0 = 0)
    (hd : HasStrictFDerivAt g (ContinuousLinearMap.id L V) 0)
    (he : ∀ᶠ x in 𝓝 (0 : V), e (g x) = x)
    (hg : ∀ᶠ x in 𝓝 (0 : V), g (e x) = x)
    (T : V ≃L[L] W) {r : ℝ} (hr : 0 < r) :
    HasStrictFDerivAt ((T ∘ e) ∘ T.symm) (ContinuousLinearMap.id L W) 0 ∧
    ∃ s : ℝ, 0 < s ∧ s < r ∧ ∀ y : W, ‖y‖ ≤ s →
      ‖T.symm y‖ < r ∧
      (T ∘ e ∘ T.symm) ((T ∘ g ∘ T.symm) y) = y ∧
      (T ∘ g ∘ T.symm) ((T ∘ e ∘ T.symm) y) = y := by
  refine ⟨(jabNSeven_inverse_change_basis hg0 hd he T).2, ?_⟩
  have ht : Tendsto T.symm (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using T.symm.continuous.tendsto (0 : W)
  have h : ∀ᶠ y in 𝓝 (0 : W), ‖T.symm y‖ < r ∧
      e (g (T.symm y)) = T.symm y ∧ g (e (T.symm y)) = T.symm y := by
    filter_upwards [ht.eventually (show ∀ᶠ z in 𝓝 (0 : V), z ∈ Metric.ball (0 : V) r from Metric.ball_mem_nhds _ hr),
      ht.eventually he, ht.eventually hg] with y hy h1 h2
    exact ⟨by simpa only [Metric.mem_ball, dist_zero_right] using hy, h1, h2⟩
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨min δ r / 2, by positivity, (half_lt_self (lt_min hδ hr)).trans_le
    (min_le_right _ _), ?_⟩
  intro y hy
  have hy' : ‖y‖ < δ := hy.trans_lt ((half_lt_self (lt_min hδ hr)).trans_le
    (min_le_left _ _))
  obtain ⟨hb, h1, h2⟩ := hsub (show y ∈ Metric.ball (0 : W) δ by
    simpa only [Metric.mem_ball, dist_zero_right] using hy')
  exact ⟨hb, by simp only [Function.comp_apply, T.symm_apply_apply, h1, T.apply_symm_apply],
    by simp only [Function.comp_apply, T.symm_apply_apply, h2, T.apply_symm_apply]⟩

end Q484.AddGauss

