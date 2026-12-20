import Q484.SignedFull.SinglePaidOrbitMatrix37
import Q484.SignedFull.SinglePaidOrbitColumns36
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
theorem singlePaidOrbitLocal38 {I : Type} [LinearOrder I] [Fintype I] [Fintype (PairIndex I)]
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
    (mult : ℕ) (hmult : 0 < mult) {grid : ℕ} (x : MarkParam I (PairIndex I) → Fin grid) :
    let coeff := fun (σ : F →ₐ[ℚ] ℂ) w => σ (MvPolynomial.eval (fun j => gridNode F (x j))
      (coefficients row col r₀ f a F w))
    let M := fun t : L₀ →ₐ[ℚ] ℂ => (2 * Real.pi * Complex.I : ℂ) •
      ((singleMatrix (markedIncrementMatrix row col (fullPoint a (some x)) (mult:ℂ)
        (by exact_mod_cast hmult.ne') (Ω t) (U t) (hU t))).submatrix single single)ᵀ
    let s := (τ.toRingHom.comp (algebraMap L₀ F)).toRatAlgHom
    singlePaidMultipleAt32 row col (U s) (hU s) r₀ (seq t) (aux t) pool hq hdiv forms scalar →
    ∀ γ : F ≃ₐ[L] F,
      let s' := ((orbitEmbedding τ γ).toRingHom.comp (algebraMap L₀ F)).toRatAlgHom
      let m := seq t
      let k := 2*r₀
      let G := Multiplicative (Fin d → ZMod (m^k))
      let y := fun j => gridNode F (x j)
      let h₀ := fun u : Fin k → Fin d => MvPolynomial.eval y
        (coefficients row col r₀ f a F (selectCol ∘ single ∘ u))
      ∀ [Nonempty (Fin ⌈(X m)^3⌉₊)]
        {D E : ℝ} {target : Option ℝ} {power : ℕ} {K Cside C : ℝ}
        (g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ) (χ : G → G →* Fˣ) (ζ : F)
        (op : (Fin k × Fin ⌈(X m)^3⌉₊) → BoundedFrequency d m →
          Matrix (JetIndex d (jetOrder m) × G) (JetIndex d (jetOrder m) × G)
            (MvPolynomial (MarkParam I (PairIndex I)) F)),
      LocalModel D E target power K Cside C g (globalFullTransform (fun _ : Fin k => M s')
        (fun u => coeff (orbitEmbedding τ γ) (selectCol ∘ single ∘ u)))
        (orbitEmbedding τ γ).toRingHom divisionQ (fun _ => χ) h₀ ζ
        (fun r u => (op r u).map (MvPolynomial.eval y)) →
      LocalModel D E target power K Cside C g (globalFullTransform (fun _ : Fin k => M s)
        (fun u => coeff τ (selectCol ∘ single ∘ u)))
        (orbitEmbedding τ γ).toRingHom divisionQ (fun _ => χ) h₀ ζ
        (fun r u => (op r u).map (MvPolynomial.eval y)) := by
  intro coeff M s paid γ s' m k G y h₀ ne D E target power K Cside C g χ ζ op model
  have h := singlePaidOrbitMatrix37 τ row col U hU Ω seq aux r₀ t pool hq hdiv forms scalar
    single f a mult hmult x paid γ
  rw [← h.2.1]
  exact model

#print axioms singlePaidOrbitLocal38
end Q484.CompareFull.Split
