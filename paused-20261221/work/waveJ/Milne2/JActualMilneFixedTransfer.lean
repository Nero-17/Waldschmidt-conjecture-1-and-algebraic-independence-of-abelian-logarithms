import JActualMilneBoundaryLimit
namespace Q484.Spectral
open Real Filter Topology MeasureTheory Q484.Tensor Q484.OneEquation
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 1400000

theorem milneFixedTransfer (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (flat : atgComplexFlat25)
    {r : ℕ} [Nontrivial (Fin r)] {J : Type} [Fintype J]
    (P : ∀ R, J → FixedPorts r R) (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ)
    (i : J → Bool × ℝ → Fin r) (H : MeshChamberData P x direction i)
    (hi : ∀ e, Measurable (i e)) (hm : ∀ R a, (P R a).m = (P 0 a).m)
    {δ : ℝ} (hδ : 0 < δ) (b q : ℕ) (ε l u M A L : ℝ)
    (hq : 0 < q) (he : 0 ≤ ε) (hl : log (1+3*ε) / log 2 < l)
    (hu : (b : ℝ) / (b + (q : ℝ)) < u)
    (hl0 : 0 ≤ l) (hu0 : 0 ≤ u) (hM : 0 ≤ M) (hA : 0 ≤ A) (hL : 0 ≤ L) :
    let y := (Subtype.val : ↥(sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ) → ℝ × ℝ)
    let admissible := terminalImage (targetImages ordinaryTargets) y
    ∃ T : ℝ, 0 ≤ T ∧ (∀ K d, admissible K d → d ≤ T) ∧
      (let N := fun R : ℕ => R^(r+2)
       let rate := fun R : ℕ => sweepCommonRate (u*q-(1-u)*b)
         ((2 : ℝ)^(-l)*(1+3*ε)) (meshLoad P R) R
       (∀ R (hr : 0 < R), 0 < rate R * N R →
         MeshBoundarySample (P R) (latticeMeshMap (P R) x origin hr hδ) admissible
           (N R) (b*(R*N R)) (rate R) (gridUniformCost r R M A L l u (2 * meshLoad P R) δ T)) →
       ∃ loss : ℕ → ℝ, Tendsto (fun R => loss R / (R : ℝ)^(r+2)) atTop (𝓝 0) ∧
         ∀ᶠ R in atTop, meshFlux P x origin direction i directionMeasure δ R ≤
           gridUniformCost r R M A L l u (2 * meshLoad P 0) δ T + loss R) := by
  intro y admissible
  letI := sweepMesh_nontrivial_of_injective x origin H.injective hδ
  obtain ⟨T,hT,hscale⟩ := milneFixedScale y origin
  refine ⟨T,hT,hscale,?_⟩
  have flux : terminalFluxLaw (targetImages ordinaryTargets) := terminalFluxOfLegs (targetImages ordinaryTargets)
    (chamberLegFlux_of_terminal ordinaryTargets (fun _ h => h.1)
      (fun _ h => ImageTarget.kirszbraun.extension h.2)
      (inputsFromATG25 extension comparison boundary flat).1)
  have transfer : MeshBoundaryFlux P x origin direction i directionMeasure hδ admissible := by
    refine meshBoundaryFlux_of_image (targetImages ordinaryTargets) P x origin i hδ
      (milneOrdinaryNormal y) ?_ (flux P x origin i hδ H hi hm)
    rintro f ⟨U,ht,a,p,hf⟩ D _
    rw [hf.value,ht.1.zero,mul_zero]
  exact meshBoundaryTransfer P x origin direction i directionMeasure hδ admissible transfer
    b q ε l u M A L T H.sites hm hq he hl hu hl0 hu0 hM hA hL hT

end Q484.Spectral
