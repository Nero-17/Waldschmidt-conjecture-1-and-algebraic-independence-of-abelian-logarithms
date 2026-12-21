import JZTorNonzero

open Filter Topology
namespace Q484.Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem fwAnalyticDiagonalTerm {U : Set E} {f : E → ℂ}
    (hf : AnalyticOnNhd ℝ f U) (hU : IsPreconnected U)
    (hne : ∃ y ∈ U, f y ≠ 0) {x : E} (hx : x ∈ U)
    {p : FormalMultilinearSeries ℝ E ℂ} (hp : HasFPowerSeriesAt f p x) :
    ∃ n : ℕ, ∃ v : E, p n (fun _ => v) ≠ 0 := by
  obtain ⟨r, hr⟩ := hp
  obtain ⟨z, hz, hnz⟩ := fwAnalyticNonzeroInChart hf hU hne hx
    (EMetric.ball_mem_nhds x hr.r_pos)
  have hs := hr.hasSum_sub hz
  by_contra h
  have hzero : (fun n : ℕ => p n (fun _ => z - x)) = fun _ => (0 : ℂ) := by
    funext n
    exact Classical.byContradiction fun hn => h ⟨n, z - x, hn⟩
  apply hnz
  apply hs.unique
  rw [hzero]
  exact hasSum_zero

theorem fwAnalyticTaylorWitness {U : Set E} {f : E → ℂ}
    (hf : AnalyticOnNhd ℝ f U) (hU : IsPreconnected U)
    (hne : ∃ y ∈ U, f y ≠ 0) {x : E} (hx : x ∈ U) :
    ∃ p : FormalMultilinearSeries ℝ E ℂ, HasFPowerSeriesAt f p x ∧
      ∃ n : ℕ, ∃ v : E, p n (fun _ => v) ≠ 0 := by
  obtain ⟨p, hp⟩ := hf x hx
  exact ⟨p, hp, fwAnalyticDiagonalTerm hf hU hne hx hp⟩

end Q484.Local
