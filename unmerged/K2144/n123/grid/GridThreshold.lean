import Q484.OnePlaceFull.FixedLetters
import Q484.Moving25.Probe
import Q484.CompareFull.Initial
import Q484.OnePlaceFull.FixedStation
import Q484.OnePlaceFull.Letters
import Q484.OnePlaceFull.LetterBudget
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

open Q484.OneEquation Q484.Moving25
theorem fixedLettersGridThreshold25 (B : Type) [Field B] [NumberField B] [Algebra B ℂ]
    (imag : B) (himag : imag^2 = -1) {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d) (p : ℕ) [Fact p.Prime]
    (e : ℕ) (C E : ℝ) (hE : 0 ≤ E)
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (plane : atgComplexFlat25) :
    ∃ accuracy : ℝ, 0 < accuracy ∧ ∀ (power vcount : ℕ) (η₀ K₀ C₀ b : ℝ),
    0 < η₀ → 0 ≤ C₀ →
    let z := 10 * (((2*(k+65):ℕ):ℝ) + 5)
    ∀ cGrid : ℝ, b + 2 ≤ cGrid → ∀ᶠ j in atTop,
      fixedLettersExcluded B M D k (exponent d k) p e C E accuracy d
        (k * (3 * 2^k)) power η₀ (2*(2*(z+1)+1)) z K₀ C₀
        (fun i => (gridZ (M i))⁻¹) vcount b cGrid j := by
  obtain ⟨data, ext, flux, seed⟩ := probeInputs25 extension comparison boundary plane
  obtain ⟨accuracy, ha, run⟩ := fixedLettersComparison B imag himag hm hd hr hl hk hdim
    p e C E hE ordinaryTargets data ext flux seed
  refine ⟨accuracy, ha, ?_⟩
  intro power vcount η₀ K₀ C₀ b hη₀ hC₀ z
  intro cGrid hc
  have hz : 41 ≤ z := by
    unfold z
    linarith only [Nat.cast_nonneg (α := ℝ) (2*(k+65))]
  exact run (k * (3 * 2^k)) power η₀ (2*(2*(z+1)+1)) z
    (((2*(k+65):ℕ):ℝ)+5) K₀ C₀ _ hη₀ hz le_rfl (by linarith) le_rfl hC₀
    (Q484.CompareFull.initialGrid hm k) vcount b cGrid hc

#print axioms fixedLettersGridThreshold25
end Q484.OnePlaceFull

