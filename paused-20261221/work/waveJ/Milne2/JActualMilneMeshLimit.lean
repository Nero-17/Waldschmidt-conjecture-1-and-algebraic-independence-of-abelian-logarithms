import JActualMilneFixedNetwork
namespace Q484.Spectral
open Filter Topology

theorem milneMeshLimit {w M C : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → ∃ (r : ℕ) (flux loss : ℕ → ℝ),
      Tendsto (fun R => loss R / (R : ℝ) ^ (r+2)) atTop (𝓝 0) ∧
      (∀ᶠ R : ℕ in atTop, (R : ℝ) ^ (r+2) * w ≤ flux R + (R : ℝ) ^ (r+2) * (C*δ)) ∧
      ∀ᶠ R : ℕ in atTop, flux R ≤ (R : ℝ) ^ (r+2) * (M + 2*δ*C) + loss R) :
    w ≤ M := by
  have hfixed : ∀ δ : ℝ, 0 < δ → w ≤ M + 3 * δ * C := by
    intro δ hδ
    obtain ⟨r,flux,loss,hlim,hlo,hhi⟩ := h δ hδ
    have hev : ∀ᶠ R : ℕ in atTop, w ≤ M + 3 * δ * C + loss R / (R : ℝ) ^ (r+2) := by
      filter_upwards [hlo,hhi,eventually_gt_atTop (0 : ℕ)] with R hl hu hR
      have hp : 0 < (R : ℝ) ^ (r+2) := by positivity
      rw [add_comm (M + 3 * δ * C),← sub_le_iff_le_add,le_div_iff₀ hp]
      linarith only [hl,hu]
    have ht : Tendsto (fun R : ℕ => M + 3 * δ * C + loss R / (R : ℝ) ^ (r+2))
        atTop (𝓝 (M + 3 * δ * C + 0)) := tendsto_const_nhds.add hlim
    simpa only [add_zero] using ge_of_tendsto ht hev
  have ht : Tendsto (fun δ : ℝ => M + 3 * δ * C)
      (𝓝[>] (0 : ℝ)) (𝓝 (M + 3 * 0 * C)) :=
    tendsto_const_nhds.add ((tendsto_const_nhds.mul
      (tendsto_id.mono_left nhdsWithin_le_nhds)).mul tendsto_const_nhds)
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), w ≤ M + 3 * δ * C := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact hfixed δ hδ
  simpa using ge_of_tendsto ht hev

end Q484.Spectral
