import Q484.SignedFull.SinglePaidOrbit34
import Q484.SignedFull.SingleOrbitCoefficients35
import Q484.SignedFull.SinglePaidMultipleAt32
import Q484.SignedFull.SingleOrbitBase33
import Q484.SignedFull.SinglePhysicalSource28
import Q484.SignedFull.SinglePoincarePaidApplyV7
import Q484.SignedFull.SinglePoincareNormalizedV7
import Q484.SignedFull.SinglePaidPullSampling28
open Q484.Height Q484.Signed.Direct Q484.Height.MarkedProjection Q484.HeightDisk Q484.Arch Q484.ChartPhysical
namespace Q484.CompareFull.Split
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open Q484.Crystal Q484.Mixed Q484.Local
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

open Filter Q484.Signed Q484.QuantTheta Q484.Main Q484.NodeVary Q484.Stopping Matrix
theorem singlePaidOrbitColumns36 {I : Type} [LinearOrder I] [Fintype I] [Fintype (PairIndex I)]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {L₀ L F : Type} [Field L₀] [Field L] [Field F]
    [NumberField L₀] [NumberField L] [NumberField F]
    [Algebra L₀ L] [Algebra L F] [Algebra L₀ F]
    [IsScalarTower L₀ L F] [IsScalarTower ℚ L F]
    (τ : F →ₐ[ℚ] ℂ) (row col : PairIndex I → I)
    (U : (L₀ →ₐ[ℚ] ℂ) → Matrix (Fin 2) (Fin 2) ℂ) (hU : ∀ s, (U s).det ≠ 0)
    (Ω : (L₀ →ₐ[ℚ] ℂ) → ((ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)))
    (seq aux : ℕ → ℕ) (r₀ t : ℕ) [NeZero (seq t ^ (2*r₀))]
    (pool : Finset ℕ) [∀ l : ↥pool, Fact l.val.Prime]
    (hq : aux t ∣ seq t ^ (2*r₀)) (hdiv : ∀ l : ↥pool, l.val ∣ seq t ^ (2*r₀))
    (forms : Set ((Fin (2*r₀) → SingleCol I (PairIndex I)) → ℤ))
    (scalar : Fin (2*r₀) → SingleCol I (PairIndex I))
    {d : ℕ} (single : Fin d ≃ SingleCol I (PairIndex I))
    (f : MvPolynomial (MarkIndex I (PairIndex I)) ℚ) (a : MarkIndex I (PairIndex I) → ℤ)
    {grid : ℕ} (x : MarkParam I (PairIndex I) → Fin grid) :
    let coeff := fun (σ : F →ₐ[ℚ] ℂ) w => σ (MvPolynomial.eval (fun j => gridNode F (x j))
      (coefficients row col r₀ f a F w))
    let s := (τ.toRingHom.comp (algebraMap L₀ F)).toRatAlgHom
    singlePaidMultipleAt32 row col (U s) (hU s) r₀ (seq t) (aux t) pool hq hdiv forms scalar →
    ∀ γ : F ≃ₐ[L] F,
      let s' := ((orbitEmbedding τ γ).toRingHom.comp (algebraMap L₀ F)).toRatAlgHom
      U s' = U s ∧ Ω s' = Ω s ∧
      coeff (orbitEmbedding τ γ) = coeff τ ∧
      (∀ u : Fin (2*r₀) → Fin d, coeff (orbitEmbedding τ γ) (selectCol ∘ single ∘ u) =
        coeff τ (selectCol ∘ single ∘ u)) ∧
      singlePaidMultipleAt32 row col (U s') (hU s') r₀ (seq t) (aux t) pool hq hdiv forms scalar := by
  intro coeff s paid γ s'
  have h := singlePaidOrbit34 τ row col U hU Ω seq aux r₀ t pool hq hdiv forms scalar paid γ
  have hc : coeff (orbitEmbedding τ γ) = coeff τ :=
    (singleOrbitCoefficients35 τ row col r₀ f a x U Ω γ).2.2
  exact ⟨h.1, h.2.1, hc, fun u => congrFun hc (selectCol ∘ single ∘ u), h.2.2⟩

#print axioms singlePaidOrbitColumns36
end Q484.CompareFull.Split
