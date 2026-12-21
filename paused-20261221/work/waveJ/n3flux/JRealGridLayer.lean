import JPack1431Threshold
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
theorem fixedLettersActualLayer (B : Type) [Field B] [NumberField B] [Algebra B ℂ]
    (imag : B) (himag : imag^2 = -1) {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d) (p : ℕ) [Fact p.Prime]
    (e : ℕ) (C E : ℝ) (hE : 0 ≤ E)
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (plane : atgComplexFlat25) :
    ∃ accuracy : ℝ, 0 < accuracy ∧
    ∀ (I : Type) [Finite I] (power vcount : I → ℕ) (η₀ K₀ C₀ b cGrid : I → ℝ),
    (∀ i, 0 < η₀ i) → (∀ i, 0 ≤ C₀ i) → (∀ i, b i + 2 ≤ cGrid i) →
    ∀ good : ℕ → Prop, (∃ᶠ j in atTop, good j) → ∀ j₀ : ℕ,
    ∃ j ≥ j₀, good j ∧ ∀ i,
      let z := 10 * (((2*(k+65):ℕ):ℝ) + 5)
      fixedLettersExcluded B M D k (exponent d k) p e C E accuracy d
        (k * (3 * 2^k)) (power i) (η₀ i) (2*(2*(z+1)+1)) z (K₀ i) (C₀ i)
        (fun j => (gridZ (M j))⁻¹) (vcount i) (b i) (cGrid i) j := by
  obtain ⟨accuracy, ha, run⟩ := fixedLettersSimultaneous1431 B imag himag hm hd hr hl
    hk hdim p e C E hE extension comparison boundary plane
  refine ⟨accuracy, ha, ?_⟩
  intro I inst power vcount η₀ K₀ C₀ b cGrid hη hC hc good hgood j₀
  have per := fun i => run (power i) (vcount i) (η₀ i) (K₀ i) (C₀ i) (b i)
    (hη i) (hC i) Unit (fun _ => cGrid i) (fun _ => hc i)
  have hall := Filter.eventually_all.mpr per
  obtain ⟨j,hj,hbound,htest⟩ :=
    (hgood.and_eventually ((Filter.eventually_ge_atTop j₀).and hall)).exists
  exact ⟨j,hbound,hj,fun i => htest i ()⟩
end Q484.OnePlaceFull
