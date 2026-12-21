import JRealGridLayer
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
theorem fixedLettersStageOutsideFinite (B : Type) [Field B] [NumberField B] [Algebra B ℂ]
    (imag : B) (himag : imag^2 = -1) {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d) (p : ℕ) [Fact p.Prime]
    (e : ℕ) (C E : ℝ) (hE : 0 ≤ E)
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (plane : atgComplexFlat25) :
    ∃ accuracy : ℝ, 0 < accuracy ∧
    ∀ (u : ℕ) (stage : ℕ → Fin u), ∃ r : Fin u, (∃ᶠ j in atTop, stage j = r) ∧
    ∀ (I : Type) [Finite I] (power vcount : I → ℕ) (η₀ K₀ C₀ b cGrid : I → ℝ),
    (∀ i, 0 < η₀ i) → (∀ i, 0 ≤ C₀ i) → (∀ i, b i + 2 ≤ cGrid i) →
    ∀ (bad : Finset ℕ) (j₀ : ℕ),
    ∃ j ≥ j₀, stage j = r ∧ M j ∉ bad ∧ ∀ i,
      let z := 10 * (((2*(k+65):ℕ):ℝ) + 5)
      fixedLettersExcluded B M D k (exponent d k) p e C E accuracy d
        (k * (3 * 2^k)) (power i) (η₀ i) (2*(2*(z+1)+1)) z (K₀ i) (C₀ i)
        (fun j => (gridZ (M j))⁻¹) (vcount i) (b i) (cGrid i) j := by
  obtain ⟨accuracy, ha, run⟩ := fixedLettersActualLayer B imag himag hm hd hr hl
    hk hdim p e C E hE extension comparison boundary plane
  refine ⟨accuracy, ha, ?_⟩
  intro u stage
  have hfreq : ∃ r : Fin u, ∃ᶠ j in atTop, stage j = r := by
    by_contra h
    have havoid : ∀ r : Fin u, ∀ᶠ j in atTop, stage j ≠ r := by
      intro r
      by_contra hr'
      exact h ⟨r,hr'⟩
    have hall : ∀ᶠ j in atTop, ∀ r : Fin u, stage j ≠ r :=
      Filter.eventually_all.mpr havoid
    obtain ⟨j,hj⟩ := hall.exists
    exact hj (stage j) rfl
  obtain ⟨r,hr'⟩ := hfreq
  refine ⟨r,hr',?_⟩
  intro I inst power vcount η₀ K₀ C₀ b cGrid hη hC hc bad j₀
  have avoid : ∀ᶠ j in atTop, M j ∉ bad := by
    filter_upwards [hm.eventually (eventually_gt_atTop (bad.sup id))] with j hj
    exact fun hbad => (not_lt_of_ge (Finset.le_sup (f := id) hbad)) hj
  obtain ⟨j,hj,⟨hs,hb⟩,ht⟩ := run I power vcount η₀ K₀ C₀ b cGrid hη hC hc
    (fun j => stage j = r ∧ M j ∉ bad) (hr'.and_eventually avoid) j₀
  exact ⟨j,hj,hs,hb,ht⟩
end Q484.OnePlaceFull
