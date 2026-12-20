import Q484.Moving25.Parameters
import Q484.Moving25.Probe
import Q484.CompareFull.Initial
namespace Q484.OnePlaceFull
open Q484.TraceNext
open Q484.TraceComplex
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.Perimeter Asymptotics

open Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
open Q484.OneEquation Q484.Moving25 in
theorem eventualFixedGridParametersATG {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d) (p : ℕ) [Fact p.Prime]
    (e : ℕ) (C E A η : ℝ) (hE : 0 ≤ E) (hη : 0 ≤ η)
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (plane : atgComplexFlat25) :
    ∃ accuracy : ℝ, 0 < accuracy ∧ ∀ (degree power : ℕ) (η₀ K₀ C₀ : ℝ),
      0 < η₀ → 0 ≤ C₀ → ∀ᶠ c : ℝ in atTop, (degree : ℝ) ≤ c ∧
        ∀ᶠ j in atTop,
          fixedMovingGridExcluded M D k (exponent d k) p e C E A η accuracy d
            (k * (3 * 2^k)) power η₀ (2*(2*(10*c+1)+1)) (10*c) K₀ C₀
            (fun i => (gridZ (M i))⁻¹) j := by
  obtain ⟨data, ext, flux, seed⟩ := probeInputs25 extension comparison boundary plane
  exact eventualFixedGridParameters hm hd hr hl hk hdim p e C E A η hE hη
    ordinaryTargets data ext flux seed

end Q484.OnePlaceFull
