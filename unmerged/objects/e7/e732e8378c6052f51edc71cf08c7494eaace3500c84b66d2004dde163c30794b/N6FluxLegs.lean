import Q484.Spectral.UnitTerminalFlux
open MeasureTheory
namespace Q484.Spectral
open Real Filter Topology Q484.Tensor
open scoped Classical
noncomputable section
attribute [local instance] FixedPorts.positive LatticePorts.positive

variable {r : ℕ} {J : Type} [Fintype J] {P : ∀ R, J → FixedPorts r R}
    {x : Fin r → ℝ × ℝ} {i : J → Bool × ℝ → Fin r}
    (targets : Set ImageTarget) (H : MeshChamberData P x direction i)
    (origin : ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ)


private theorem fluxPos {A : Type} {D : A → Type} [∀ a, Fintype (D a)]
    {Y : (∀ a, D a) → ℂ} (hy : Y ≠ 0) (a : A) : 0 < Fintype.card (D a) := by
  obtain ⟨z,_⟩ := Function.ne_iff.mp hy
  exact Fintype.card_pos_iff.mpr ⟨z a⟩

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 350000
theorem n6FluxLegs {N h : ℕ → ℕ} {rate cost : ℕ → ℝ} {C : ℝ}
    (seq : unitTerminalSequence targets H origin hδ N h rate cost C) :
    let S := sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ
    S.Nonempty ∧ Set.Finite (S : Set (ℝ × ℝ)) ∧
    ∀ᶠ R in atTop, ∃ hr : 0 < R,
      let snap : ↥(latticeLocations (P R)) → ↥S := latticeMeshMap (P R) x origin hr hδ
      let D := incidenceBasis snap (latticeBoundaryAlphabet (P R))
      (∀ s, 0 < Fintype.card (D s)) ∧
      (∑ s, log (Fintype.card (D s)) / log 2) ≤ C * N R ∧
      unitTerminalSample targets H Subtype.val R snap (N R) (h R) (rate R) (cost R) C := by
  intro S
  refine ⟨⟨_, sweepSnap_mem hδ (0,0) ?_ ?_⟩, S.finite_toSet, ?_⟩
  · simp only [abs_zero]; positivity
  · simp only [abs_zero]; positivity

  · filter_upwards [seq.2.2.2.2] with R hr
    obtain ⟨hp,sample⟩ := hr
    refine ⟨hp, ?_, sample.2.1, sample⟩
    exact fluxPos (D := incidenceBasis (latticeMeshMap (P R) x origin hp hδ)
      (latticeBoundaryAlphabet (P R))) (Y := sample.2.2.choose) sample.2.2.choose_spec.choose_spec.1
#print axioms n6FluxLegs
end
end Q484.Spectral



