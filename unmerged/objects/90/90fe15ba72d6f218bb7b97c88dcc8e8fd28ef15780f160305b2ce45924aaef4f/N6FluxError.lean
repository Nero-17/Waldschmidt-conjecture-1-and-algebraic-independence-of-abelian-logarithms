import Q484.Spectral.UnitTerminalFlux
open MeasureTheory
namespace Q484.Spectral
open Real Filter Topology Q484.Tensor
open scoped Classical
noncomputable section
attribute [local instance] FixedPorts.positive LatticePorts.positive

def n6FluxPreparation (targets : Set ImageTarget) : Prop :=
  ∀ {r : ℕ} [Nontrivial (Fin r)] {J : Type} [Fintype J]
    (P : ∀ R, J → FixedPorts r R) (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ)
    (i : J → Bool × ℝ → Fin r) {δ : ℝ} (hδ : 0 < δ)
    (H : MeshChamberData P x direction i), (∀ e, Measurable (i e)) →
    (∀ v ∈ directionWalls x, v ≠ 0) →
    (∀ d e, (∀ v ∈ directionWalls x, direction d v ≠ 0) →
      (∀ v ∈ directionWalls x, direction e v ≠ 0) →
      (∀ v ∈ directionWalls x, direction d v < 0 ↔ direction e v < 0) →
      (fun a => i a d) = fun a => i a e) →
    ∀ (N h : ℕ → ℕ) (rate cost : ℕ → ℝ) (C : ℝ),
    unitTerminalSequence targets H origin hδ N h rate cost C →
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ A in atTop, ∀ ε : ℝ, 0 < ε →
        ∃ rem : ℕ → ℝ, Tendsto (fun R => rem R / N R) atTop (𝓝 0) ∧
          ∀ᶠ R in atTop, chamberLegFlux P x origin i δ R ≤
            cost R + (err A + ε) * (N R : ℝ) + rem R

theorem n6FluxError {targets : Set ImageTarget}
    (prep : n6FluxPreparation targets) : unitTerminalFlux targets := by
  intro r _ J _ P x origin i δ hδ H hi hv hc N h rate cost C seq
  obtain ⟨err,lim,est⟩ := prep P x origin i hδ H hi hv hc N h rate cost C seq
  refine ⟨fun R => max 0 (chamberLegFlux P x origin i δ R - cost R), ?_, ?_⟩
  · apply tendsto_order.2
    constructor
    · intro a ha
      exact Eventually.of_forall fun R => ha.trans_le (div_nonneg (le_max_left _ _) (Nat.cast_nonneg _))
    · intro b hb
      obtain ⟨A,hA,he⟩ := (est.and (lim.eventually (gt_mem_nhds (show (0 : ℝ) < b/3 by positivity)))).exists
      obtain ⟨rem,small,bound⟩ := hA (b/3) (by positivity)
      filter_upwards [bound,small.eventually (gt_mem_nhds (show (0 : ℝ) < b/3 by positivity)),
        seq.2.1.eventually (eventually_gt_atTop 0)] with R hR hr hn
      have pos : 0 < (N R : ℝ) := by exact_mod_cast hn
      have hrem := (div_lt_iff₀ pos).mp hr
      apply (div_lt_iff₀ pos).2
      apply max_lt (mul_pos hb pos)
      have hs := mul_lt_mul_of_pos_right he pos
      linarith
  · exact Eventually.of_forall fun R => by
      linarith [le_max_right (0 : ℝ) (chamberLegFlux P x origin i δ R - cost R)]

#print axioms n6FluxError
end
end Q484.Spectral
