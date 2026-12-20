import JLGeoChartSubseq

open Filter Topology

namespace Q484.Projection.ProjectiveChart

/-- Q484_Heights_Frobenius.tex, lines 891–895. The fixed-chart
sequential criterion also applies when the maximal coordinate changes.
Take X to be the torsion locus and outside to mean off the hyperplane. -/
theorem varying_chart_sequence_of_fixed
    {I X L : Type} [Finite I] [NormedField L]
    (integral : X → I → Prop) (outside : X → Prop) (coord : X → I → L)
    (fixed : ∀ (j : I) (Q : ℕ → X), (∀ n, integral (Q n) j) →
      Tendsto (fun n => ‖coord (Q n) j‖) atTop (𝓝 0) →
      ∀ᶠ n in atTop, ¬ outside (Q n))
    (P : ℕ → X) (chart : ℕ → I)
    (hint : ∀ n, integral (P n) (chart n))
    (hlim : Tendsto (fun n => ‖coord (P n) (chart n)‖) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ¬ outside (P n) := by
  classical
  by_contra h
  have hbad : ∃ᶠ n in atTop, outside (P n) := h
  obtain ⟨ψ, hψ, hout⟩ := extraction_of_frequently_atTop hbad
  obtain ⟨j, φ, _, _, hi, ho, ht⟩ :=
    integral_chart_subsequence (fun n => P (ψ n)) (fun n => chart (ψ n))
      integral outside coord (fun n => hint (ψ n)) hout
      (hlim.comp hψ.tendsto_atTop)
  obtain ⟨n, hn⟩ := (fixed j (fun n => P (ψ (φ n))) hi ht).exists
  exact hn (ho n)

end Q484.Projection.ProjectiveChart
