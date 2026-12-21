import Q484.Boundary25.Flux
namespace Q484.Spectral
open Real Filter Topology

theorem milneBoundaryLossIff (N : ℕ → ℕ) (M flux : ℕ → ℝ)
    (hN : Tendsto N atTop atTop) :
    (∃ loss : ℕ → ℝ, Tendsto (fun R => loss R / N R) atTop (𝓝 0) ∧
      ∀ᶠ R in atTop, flux R ≤ M R + loss R) ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, flux R ≤ M R + ε * N R := by
  have hpos : ∀ᶠ R in atTop, 0 < (N R : ℝ) := by
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with R hR
    exact_mod_cast hR
  constructor
  · rintro ⟨loss,hlim,hbound⟩ ε hε
    filter_upwards [hpos,hbound,hlim.eventually (gt_mem_nhds hε)] with R hR hb hl
    have hu : loss R < ε * (N R : ℝ) := (div_lt_iff₀ hR).mp hl
    linarith
  · intro h
    let loss : ℕ → ℝ := fun R => max 0 (flux R - M R)
    refine ⟨loss,?_,?_⟩
    · apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [hpos,h (ε/2) (half_pos hε)] with R hR hb
      have hl : 0 ≤ loss R := le_max_left _ _
      have hu : loss R ≤ ε/2 * (N R : ℝ) :=
        max_le (mul_nonneg (half_pos hε).le hR.le) (by linarith)
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg hl hR.le)]
      exact lt_of_le_of_lt ((div_le_iff₀ hR).mpr hu) (half_lt_self hε)
    · exact Filter.Eventually.of_forall fun R => by
        have hl : flux R - M R ≤ loss R := le_max_right _ _
        linarith

def milneBoundaryEpsilon : Prop :=
  ∀ (S W : Finset (ℝ × ℝ)), S.Nonempty → (∀ v ∈ W, v ≠ 0) →
    ∀ (N h : ℕ → ℕ) (rate M flux : ℕ → ℝ) (C : ℝ),
    StrictMono N → Tendsto N atTop atTop → Tendsto rate atTop atTop →
    Tendsto (fun R => (log (2 + (h R : ℝ)) / log 2) / N R) atTop (𝓝 0) →
    (∀ᶠ R in atTop, boundary25Sample S W (N R) (h R) (rate R) (M R) C (flux R)) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, flux R ≤ M R + ε * N R

theorem milneBoundaryEpsilonIff : milneBoundaryEpsilon ↔ ATG58Boundary71Plane25 := by
  constructor
  · intro b S W hs hw N h r M flux C mono hn hr he ev
    exact (milneBoundaryLossIff N M flux hn).mpr (b S W hs hw N h r M flux C mono hn hr he ev)
  · intro b S W hs hw N h r M flux C mono hn hr he ev
    exact (milneBoundaryLossIff N M flux hn).mp (b S W hs hw N h r M flux C mono hn hr he ev)

end Q484.Spectral
