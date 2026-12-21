import JActualMilneCompleteTransfer
namespace Q484.Spectral
open Q484.Unnumbered20 Real Filter Topology MeasureTheory Q484.Tensor Q484.OneEquation
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 1400000

theorem milneCompleteGridSweep (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25)
    {r : ℕ} [Nontrivial (Fin r)] {J : Type} [Fintype J]
    (P : ∀ R, J → FixedPorts r R) (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ)
    (i : J → Bool × ℝ → Fin r) (H : MeshChamberData P x direction i)
    (hi : ∀ e, Measurable (i e)) (hm : ∀ R a, (P R a).m = (P 0 a).m)
    {w : ℝ} (hw : w = ∑ e, (log ((P 0 e).m : ℝ) / log 2) *
      Q484.Tensor.δ (↑((P 0 e).sites.image x) : Set (ℝ × ℝ)))
    {δ : ℝ} (hδ : 0 < δ) (b q : ℕ) (ε l u M A L : ℝ)
    (hq : 0 < q) (he : 0 ≤ ε) (hl : log (1+3*ε) / log 2 < l)
    (hu : (b : ℝ) / (b + (q : ℝ)) < u)
    (hl0 : 0 ≤ l) (hu0 : 0 ≤ u) (hM : 0 ≤ M) (hA : 0 ≤ A) (hL : 0 ≤ L) :
    let y := (Subtype.val : ↥(sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ) → ℝ × ℝ)
    let admissible := terminalImage (targetImages completeOrdinaryTargetsN6) y
    (∀ T : ℝ, 0 ≤ T → (∀ K d, admissible K d → d ≤ T) →
      (let N := fun R : ℕ => R^(r+2)
       let rate := fun R : ℕ => sweepCommonRate (u*q-(1-u)*b)
         ((2 : ℝ)^(-l)*(1+3*ε)) (meshLoad P R) R
       (∀ R (hr : 0 < R), 0 < rate R * N R →
         MeshBoundarySample (P R) (latticeMeshMap (P R) x origin hr hδ) admissible
           (N R) (b*(R*N R)) (rate R) (gridUniformCost r R M A L l u (2 * meshLoad P R) δ T)))) →
    Nonempty (SweepEstimates w M A L l u (max (2 * meshLoad P 0) (meshFluxCoefficient P directionMeasure)) δ) := by
  intro y admissible sample
  obtain ⟨T,hT,scale,transfer⟩ := milneCompleteTransfer extension comparison boundary
    P x origin i H hi hm hδ b q ε l u M A L hq he hl hu hl0 hu0 hM hA hL
  obtain ⟨loss,small,upper⟩ := transfer (sample T hT scale)
  refine ⟨sweepOfUniformGrid r w M A L l u (max (2 * meshLoad P 0) (meshFluxCoefficient P directionMeasure)) δ T hT hl0 hu0
    (meshFlux P x origin direction i directionMeasure δ) loss small ?_ ?_⟩
  · filter_upwards [milneChamberFluxLower P x origin i H hi hm hw hδ] with R lower
    rw [← chamberLegFlux_eq P x origin i δ R (H.sites R) (hm R)] at lower
    rw [← sub_le_iff_le_add, ← mul_sub]
    exact (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le) _)
      (by positivity)).trans lower
  · filter_upwards [upper] with R hR
    exact hR.trans (add_le_add (gridUniformCost_mono hl0 hu0 hδ.le (le_max_left _ _)) le_rfl)

end Q484.Spectral
