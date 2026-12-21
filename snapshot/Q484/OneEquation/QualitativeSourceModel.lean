import Q484.QuantFull.CommonSource
namespace Q484.QuantTheta
open Q484.Mixed
open Q484.CompareFull Q484.Arch Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
variable {d : ℕ}
open Q484.OneEquation Q484.TraceComplex Q484.OnePlaceFull Q484.ExtensionsFull
open scoped NumberField


open Q484.Main Filter
open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem qualitativeSourceModel (k : ℕ) (e : Fin d ≃ Letter ι) {τ : ℂ} {U : Matrix ι ι ℂ}
    (hτ : τ ≠ 0) (hu : U.det ≠ 0) (v : ι → ℂ) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero (m^k)] {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F]
    [Algebra L F] [IsScalarTower ℚ L F]
    (imag : L), imag^2 = -1 → ∀ {D K₀ C₀ u T C : ℝ} {e₁ : ℕ} {E : ℝ}
      {g : (F ≃ₐ[L] F) → (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ},
    0 ≤ D → (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (m:ℝ)^e₁ →
    Q484.Local.complexBallApproximation F →
    CommonSource L 1 D K₀ C₀ u T C g ((periodDiagonal τ U * jetMatrix v).submatrix e e)ᵀ →
    ModelAt L F k d m D e₁ 1 1 E K₀ C₀ u T 1 C ⊥ g (periodVector τ U v ∘ e) := by
  filter_upwards [commonSource_orbit k e hτ hu v] with m orbit
  intro nz L F _ _ _ _ _ _ imag himag D K₀ C₀ u T C e₁ E g hD hfield fw common
  have h := sourceModel (E := E) hD hfield fw (orbit imag himag common)
  rw [show ((1:ℝ)+1)/2 = 1 by norm_num, Real.rpow_one] at h
  exact h

#print axioms qualitativeSourceModel
end Q484.QuantTheta
