import Mathlib

open Filter Topology

theorem Q484.Unnumbered.strongMinN6 {Y : Type} [MetricSpace Y] [CompleteSpace Y] [Nonempty Y]
    (f : Y → ℝ) (hc : Continuous f) (hb : BddBelow (Set.range f))
    (hm : ∀ u v, ∃ w, f w ≤ (f u + f v)/2 - dist u v ^ 2 / 4) :
    ∃ b, ∀ y, f b ≤ f y := by
  let a := sInf (Set.range f)
  have low (y : Y) : a ≤ f y := csInf_le hb (Set.mem_range_self y)
  have approx (n : ℕ) : ∃ y, f y < a + ((n : ℝ) + 1)⁻¹ := by
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := exists_lt_of_csInf_lt (Set.range_nonempty f)
      (show a < a + ((n : ℝ) + 1)⁻¹ by exact lt_add_of_pos_right _ (by positivity))
    exact ⟨y, hy⟩
  choose x hx using approx
  have hlim : Tendsto (fun n => f (x n)) atTop (𝓝 a) := by
    have ht : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop.atTop_add_const_right (1 : ℝ)).inv_tendsto_atTop
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := a)).add ht)
      (fun n => low _) (fun n => (hx n).le)
  have hC : CauchySeq x := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually
      (gt_mem_nhds (show a < a + ε^2/4 by nlinarith)))
    refine ⟨N, fun m hm' n hn' => ?_⟩
    obtain ⟨w, hw⟩ := hm (x m) (x n)
    have h1 : f (x m) < a + ε^2/4 := hN m hm'
    have h2 : f (x n) < a + ε^2/4 := hN n hn'
    nlinarith [low w, dist_nonneg (x := x m) (y := x n)]
  obtain ⟨b, hb'⟩ := cauchySeq_tendsto_of_complete hC
  have he : f b = a := tendsto_nhds_unique (hc.continuousAt.tendsto.comp hb') hlim
  exact ⟨b, fun y => he ▸ low y⟩
