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
def n6TerminalLegData {S : Type} [Fintype S] (y : S → ℝ × ℝ) (R : ℕ)
    (snap : ↥(latticeLocations (P R)) → S) (N h : ℕ) (rate cost C : ℝ) : Prop :=
    let D := incidenceBasis snap (latticeBoundaryAlphabet (P R))
    (∀ s, 0 < Fintype.card (D s)) ∧
      (∑ s, log (Fintype.card (D s)) / log 2) ≤ C * N ∧
      unitTerminalSample targets H y R snap N h rate cost C

private theorem sampleLegs {S : Type} [Fintype S] {y : S → ℝ × ℝ} {R : ℕ}
    {snap : ↥(latticeLocations (P R)) → S} {N h : ℕ} {rate cost C : ℝ}
    (sm : unitTerminalSample targets H y R snap N h rate cost C) :
    n6TerminalLegData targets H y R snap N h rate cost C := by
  have saved := sm
  obtain ⟨_,bits,Y,V,hY,_⟩ := sm
  exact ⟨fluxPos (D := incidenceBasis snap (latticeBoundaryAlphabet (P R))) (Y := Y) hY,bits,saved⟩

theorem n6FluxLegs {N h : ℕ → ℕ} {rate cost : ℕ → ℝ} {C : ℝ}
    (seq : unitTerminalSequence targets H origin hδ N h rate cost C) :

    (sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ).Nonempty ∧ Set.Finite (sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ : Set (ℝ × ℝ)) ∧
    ∀ᶠ R in atTop, ∃ hr : 0 < R,
      n6TerminalLegData targets H Subtype.val R (latticeMeshMap (P R) x origin hr hδ) (N R) (h R) (rate R) (cost R) C := by

  refine ⟨⟨_, sweepSnap_mem hδ (0,0) ?_ ?_⟩, Finset.finite_toSet _, ?_⟩
  · simp only [abs_zero]; positivity
  · simp only [abs_zero]; positivity

  · filter_upwards [seq.2.2.2.2] with R hr
    obtain ⟨hp,sample⟩ := hr
    exact ⟨hp, sampleLegs targets H (R := R) (snap := latticeMeshMap (P R) x origin hp hδ) (y := Subtype.val) sample⟩
#print axioms n6FluxLegs
end
end Q484.Spectral






