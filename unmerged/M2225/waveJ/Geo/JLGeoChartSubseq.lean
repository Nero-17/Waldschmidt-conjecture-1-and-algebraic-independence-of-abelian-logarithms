import Q484.Corpet25.Model

open Filter Topology

namespace Q484.Projection.ProjectiveChart

/-- Keep the original points and the original choice of integral chart
while passing to one fixed chart along a subsequence. -/
theorem integral_chart_subsequence
    {I X L : Type} [Finite I] [NormedField L]
    (P : ℕ → X) (chart : ℕ → I) (integral : X → I → Prop)
    (outside : X → Prop) (coord : X → I → L)
    (hint : ∀ n, integral (P n) (chart n))
    (hout : ∀ n, outside (P n))
    (hlim : Tendsto (fun n => ‖coord (P n) (chart n)‖) atTop (𝓝 0)) :
    ∃ (j : I) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ n, chart (φ n) = j) ∧
      (∀ n, integral (P (φ n)) j) ∧
      (∀ n, outside (P (φ n))) ∧
      Tendsto (fun n => ‖coord (P (φ n)) j‖) atTop (𝓝 0) := by
  classical
  have h : ∃ j, ∃ᶠ n in atTop, chart n = j := by
    by_contra hn
    have hall : ∀ j, ∀ᶠ n in atTop, chart n ≠ j := by
      intro j
      exact not_frequently.mp (fun hj => hn ⟨j, hj⟩)
    obtain ⟨n, hne⟩ := (eventually_all.mpr hall).exists
    exact hne (chart n) rfl
  obtain ⟨j, hj⟩ := h
  obtain ⟨φ, hφ, heq⟩ := extraction_of_frequently_atTop hj
  refine ⟨j, φ, hφ, heq, ?_, fun n => hout (φ n), ?_⟩
  · intro n
    rw [← heq n]
    exact hint (φ n)
  · exact (hlim.comp hφ.tendsto_atTop).congr'
      (Eventually.of_forall fun n => by simp only [Function.comp_apply, heq n])

end Q484.Projection.ProjectiveChart
