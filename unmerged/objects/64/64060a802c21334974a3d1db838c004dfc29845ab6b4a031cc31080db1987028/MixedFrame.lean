import Q484.CompareFull.MixedModelAt
import Q484.OneEquation.ActualMixedJet
namespace Q484.CompareFull
open Q484.Mixed Filter
open Q484.CompareFull Q484.Arch Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false

open Q484.ChartPhysical Q484.FourierCut
open Q484.OneEquation Q484.TraceComplex Q484.OnePlaceFull Q484.ExtensionsFull
open scoped NumberField Matrix
open Q484.Main Q484.Division Q484.Geometry
theorem mixedFrameModelAt {I J V : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [AddCommGroup V] [Module ℂ V] {d : ℕ}
    (index : Fin d ≃ Q484.Main.Letter (I ⊕ J)) (frame : (I → ℂ) ≃ₗ[ℂ] V)
    (t : V ≃ₗ[ℂ] (I → ℂ)) (y : V) (w : J → ℂ) (k : ℕ) :
    let ω := (2 : ℂ) * Real.pi * Complex.I
    let U := ω • period (T := J) (periodMatrix frame t)⁻¹ ω⁻¹
    let v := Sum.elim (t y) w
    ∀ᶠ m : ℕ in atTop,
    let Copies := Fin ⌈(X m)^3⌉₊
    let R₀ := Fin k × Copies
    let G := Multiplicative (Fin d → ZMod (m^k))
    let A₀ := JetIndex d (jetOrder m) × G
    let I₀ := JetIndex d (jetOrder m) × (Fin d → Fin (m^k))
    let M := mixedPeriod index ω U v
    ∀ [NeZero (m^k)] {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F]
    [Algebra L F] [IsScalarTower ℚ L F]
    (D : ℝ) (e₁ : ℕ) (E C₀ u T C : ℝ)
    (S : AddSubgroup ((Fin k → Fin d) → ZMod (m^k)))
    (g : (F ≃ₐ[L] F) → (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ)
    (σ : F →ₐ[ℚ] ℂ) (imag : L) (himag : imag^2 = -1)
    (ζ : F) (hζ : σ ζ = ZMod.stdAddChar (1 : ZMod (m^k))) (hroot : ζ ^ (m^k) = 1)
    (left : R₀ → BoundedFrequency d m → Matrix A₀ A₀ F)
    (corr : Matrix A₀ A₀ F) (bad : ℕ)
    (hbad : ((bad + (1-corr).rank : ℕ):ℝ) ≤ C*((smoothR m)^30)⁻¹*Fintype.card A₀)
    (hleft : ∀ (r : R₀) (w : BoundedFrequency d m), ∃ L' E' : Matrix A₀ A₀ ℂ,
      (left r w).map σ.toRingHom = autoFrequency (m^k) (fun _ : Fin k => M) (jetOrder m) r w + L' + E' ∧
      L'.rank ≤ bad ∧ ∀ i j, ‖E' i j‖ ≤ (2:ℝ)^(-((m:ℝ)*(smoothR m)^T)))
    (den : Ideal (𝓞 F)) (hne : den ≠ ⊥)
    (hlog : normalizedLogNorm den ≤ (m:ℝ)*(smoothR m)^u*Real.log 2)
    (hden : ∀ r w i j, IdealClears den ((left r w * corr) i j))
    (hsize : ∀ r w (τ : F →+* ℂ) i j, ‖τ ((left r w * corr) i j)‖ ≤ (2:ℝ)^((m:ℝ)*(smoothR m)^u))
    (hfield : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (m:ℝ)^e₁)
    (fw : Q484.Local.complexBallApproximation F)
    (ℓ a a₁ : ℕ) (hl : 0 < ℓ) 
    (hn : ℓ * ⌊smoothR m⌋₊ ^ 40 ≤ m^k)
    (hrank : (1-corr).rank * ⌊smoothR m⌋₊^31 ≤ a₁ * Fintype.card A₀),
    let R := ⌊smoothR m⌋₊
    let P := (m:ℝ)*D^(2*exponent d k)
    (3 * (ℓ * R ^ 40) : ℕ) ≤ P*(smoothR m)^C₀ →
    (∀ γ : F ≃ₐ[L] F, γ ≠ 1 →
      let τ := (orbitEmbedding σ γ).toRingHom
      ∀ (r : R₀) (w : BoundedFrequency d m),
      let basis := signedColumns (jetOrder m) (fun x : G => gridPoint (residuePoint ((g γ).val.mulVec x.toAdd)))
        (symbolDirections M) (Q484.Arch.frequency (N := m^k) (fun i : JetIndex d (jetOrder m) => i.val))
      ∃ (inv : Matrix I₀ A₀ ℂ) (err : Matrix A₀ A₀ ℂ) (block Z : Matrix I₀ I₀ ℂ),
      inv * basis = 1 ∧
      inv * ((left r w).map τ - err) * basis = block + Z ∧
      (∀ x y, frequencyBox ℓ R x ≠ frequencyBox ℓ R y → block x y = 0) ∧
      Z.rank * R^31 ≤ a * Fintype.card A₀ ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ (2:ℝ)^(-(P*(smoothR m)^(2:ℝ))) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) block‖ ≤ 2^(P*(smoothR m)^C₀)) →
    ModelAt L F k d m D e₁ 1 1 E ((2:ℝ)^30*a + 2^30*a₁) C₀ u T 1 C S g
      (periodVector ω U v ∘ index) := by
  intro ω U v
  have hw : ω ≠ 0 := complexTorusPeriod_ne
  have hU : IsUnit U.det := mixed_det_unit (T := J) hw _ _
    (Matrix.mul_nonsing_inv _ (periodMatrix_unit frame t))
  exact mixedModelAt index ω U v hw hU k
#print axioms mixedFrameModelAt
end Q484.CompareFull
