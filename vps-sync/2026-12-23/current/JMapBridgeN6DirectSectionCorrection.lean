import JMapBridgeN6CoreProjectionResidual
import JMapBridgeN6BoundedRangeFactor
import JMapBridgeN6LpSectionSpan

namespace Q484.PackSeven
open MeasureTheory Q484.Projection
open scoped InnerProductSpace
set_option maxHeartbeats 2400000

/- N6Kodaira, TeX 854. At the correction input of N6DirectCorrectionJet
use T below on the actual differential. Supply D, the two isometries,
the spectral estimate with its nonnegative constant, and the finite
closed lifts w of the sections σ with their L² evaluation representatives
for the same Jlp. No extension operator is required as input. -/
theorem n6DirectSectionCorrection {I E H U : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    {X Sec : Type*} [MeasurableSpace X] {μ : Measure X}
    [AddCommGroup Sec] [Module ℝ Sec]
    (D : I → E →ₗ[ℝ] E)
    (ιH : PiLp 2 (fun _ : I => E) →ₗᵢ[ℝ] H) (ιU : E →ₗᵢ[ℝ] U)
    (C : ℝ) (hC : 0 ≤ C) {m : ℕ} (w : Fin m → E)
    (closed : ∀ j i, D j (w i) = 0)
    (spectral : ∀ u : E, (∀ i, ⟪ιU (w i), ιU u⟫_ℝ = 0) →
      ‖ιU u‖ ≤ C * ‖n6CoreForm ιH (fun j => D j u)‖)
    (Jlp : U →ₗᵢ[ℝ] Lp ℂ 2 μ) (σ : Fin m → Sec)
    (value : Sec →ₗ[ℝ] (X → ℂ))
    (basisRep : ∀ i, n6LpRep Jlp (ιU (w i)) (value (σ i))) :
    let d := fun u => n6CoreForm ιH (fun j => D j u)
    ∃ T : H →L[ℝ] U, ∀ u : E, ‖T (d u)‖ ≤ C * ‖d u‖ ∧
      ∃ sec : Sec, n6LpRep Jlp (ιU u - T (d u)) (value sec) := by
  intro d
  let vectors := fun i => ιU (w i)
  obtain ⟨r,hr⟩ := n6CoreProjectionResidual D ιH ιU C vectors w
    (fun _ => rfl) closed spectral
  let δ : E →ₗ[ℝ] H := ιH.toLinearMap.comp
    ((WithLp.linearEquiv 2 ℝ (I → E)).symm.toLinearMap.comp (LinearMap.pi D))
  have hd (u : E) : δ u = d u := rfl
  have bound (u : E) : ‖r u‖ ≤ C * ‖δ u‖ := by
    rw [hd]
    exact (hr u).1
  obtain ⟨T,hT,_⟩ := n6BoundedRangeFactor δ r C hC bound
  have represent := (n6LpSectionSpan Jlp σ vectors value basisRep).2.2.1
  refine ⟨T,fun u => ?_⟩
  rw [← hd u,hT u]
  exact ⟨bound u,represent _ (hr u).2.1⟩

#print axioms n6DirectSectionCorrection
end Q484.PackSeven
