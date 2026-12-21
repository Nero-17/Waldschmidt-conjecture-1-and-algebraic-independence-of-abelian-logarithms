import Q484.Main.LogarithmsRankFromATG25

namespace Q484.Spectral
open Filter Topology Q484.Tensor
open scoped Classical

theorem terminalExcessN3 {r : ℕ} [Nontrivial (Fin r)] {J : Type} [Fintype J]
    (P : ∀ R, J → FixedPorts r R) (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ)
    (i : J → Bool × ℝ → Fin r) {δ : ℝ} (hδ : 0 < δ)
    (H : MeshChamberData P x direction i) (hi : ∀ e, Measurable (i e))
    (hv : ∀ v ∈ directionWalls x, v ≠ 0)
    (hc : ∀ d e, (∀ v ∈ directionWalls x, direction d v ≠ 0) →
      (∀ v ∈ directionWalls x, direction e v ≠ 0) →
      (∀ v ∈ directionWalls x, direction d v < 0 ↔ direction e v < 0) →
      (fun a => i a d) = fun a => i a e)
    (N h : ℕ → ℕ) (rate cost : ℕ → ℝ) (C : ℝ)
    (seq : terminalSequence Q484.OneEquation.ordinaryTargets H origin hδ N h rate cost C)
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (flat : atgComplexFlat25) :
    Tendsto (fun R => max 0 (chamberLegFlux P x origin i δ R - cost R) / (N R : ℝ))
      atTop (𝓝 0) ∧
    ∀ R, max (cost R) (chamberLegFlux P x origin i δ R) =
      cost R + max 0 (chamberLegFlux P x origin i δ R - cost R) := by
  obtain ⟨loss, hlim, hbound⟩ :=
    (inputsFromATG25 extension comparison boundary flat).1 P x origin i hδ H hi hv hc
      N h rate cost C seq
  constructor
  · have habs := hlim.abs
    rw [abs_zero] at habs
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds habs
    · exact Eventually.of_forall fun R => div_nonneg (le_max_left _ _) (by positivity)
    · filter_upwards [hbound] with R hR
      rw [abs_div, abs_of_nonneg (show 0 ≤ (N R : ℝ) by positivity)]
      exact div_le_div_of_nonneg_right
        (max_le (abs_nonneg _) ((sub_le_iff_le_add'.mpr hR).trans (le_abs_self _)))
        (by positivity)
  · intro R
    rcases le_total (cost R) (chamberLegFlux P x origin i δ R) with hR | hR
    · rw [max_eq_right hR, max_eq_right (sub_nonneg.mpr hR)]
      ring
    · rw [max_eq_left hR, max_eq_left (sub_nonpos.mpr hR), add_zero]

end Q484.Spectral
