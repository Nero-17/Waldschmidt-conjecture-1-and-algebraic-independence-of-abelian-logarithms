import Q484.MixedFull.FixedGridBridge
import Q484.MixedFull.ArbitraryComparison
namespace Q484.Mixed
open Q484.CompareFull
open Q484.TraceNext Q484.OnePlaceFull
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
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 16384


open NumberField

open Q484.Stopping

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 30000000
open Q484.PositiveSection
theorem fixedGridComparison (B : Type) [Field B] [NumberField B]
    (imag : B) (himag : imag^2 = -1) {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d) (p : ℕ) [Fact p.Prime]
    (e : ℕ) (z ηWeight : ℝ) (hz : 41 ≤ z) (hηWeight : 0 ≤ ηWeight)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    {Vars : Type} [Fintype Vars] [DecidableEq Vars]
    (origin : (Fin k → Fin d) → B) (tensor : (Fin k → Fin d) → MvPolynomial Vars B)
    {E : Type} [Field E] (ι : B →+* E) (Γ : Vars → E)
    (hΓ : ∀ j, MvPolynomial.eval₂Hom ι Γ (tensor j) = ι (origin j))
    {b₀ : ℝ} (hb₀ : 43 ≤ b₀) (hzb : b₀+5 ≤ z)
    (gridPower a : ℕ) (u T A C : ℝ) (hT : 49 ≤ T) (hu : 45 ≤ u) (huz : u+3 ≤ z) :
    ∃ accuracy : ℝ, 0 < accuracy ∧ ∀ (power : ℕ) (η₀ E₀ c K₀ C₀ : ℝ),
    0 < η₀ → 2*(2*(z+1)+1) ≤ E₀ → ((2*(k+65):ℕ):ℝ) ≤ c →
    10*c ≤ z → 0 ≤ C₀ →
    ∀ (cGrid : ℝ), b₀+2 ≤ cGrid → ∃ t : ℝ, 0 < t ∧ ∀ {b : ℕ → ℝ}, (∀ᶠ i in atTop, 1 ≤ b i) →
    (fun i => Real.log (b i)) =o[atTop] (fun i => Real.log (D i)) →
    ∀ᶠ j in atTop,
    RawArbitraryGrid B imag M D k d p e power E₀ z K₀ C₀ ηWeight accuracy Vars origin tensor ι Γ gridPower b₀ cGrid a u T A C j
      (fun S y => Close S (D j) η₀ ((2:ℝ)^(-(((M j:ℝ)*D j^(2*exponent d k))*smoothR (M j)^t))) y) ∧
    RawArbitraryGrid B imag M D k d p e power E₀ z K₀ C₀ ηWeight accuracy Vars origin tensor ι Γ gridPower b₀ cGrid a u T A C j
      (fun S y => Four S (D j) (b j) (M j) y) := by
  obtain ⟨c₀,A',hc₀,bridge⟩ := fixedGridBridge imag hm hd p e hb₀ hzb origin tensor ι Γ hΓ
    gridPower a u T A C
  obtain ⟨accuracy,hpos,run⟩ := arbitraryGridComparison B imag himag hm hd hr hl hk hdim p e
    z ηWeight hz hηWeight targets data ext flux seed a c₀ hc₀ u T A' C hT hu huz
  refine ⟨accuracy,hpos,?_⟩
  intro power η₀ E₀ c K₀ C₀ hη₀ hE₀ hc hzc hC₀ cGrid hbc
  obtain ⟨t,ht,run'⟩ := run power η₀ E₀ c K₀ C₀ hη₀ hE₀ hc hzc hC₀
    (Fintype.card Vars) b₀ cGrid hbc
  refine ⟨t,ht,?_⟩
  intro b hb hlog
  filter_upwards [run' hb hlog,bridge] with j ex step
  constructor
  · exact step power E₀ K₀ C₀ ηWeight accuracy cGrid
      (fun S y => Close S (D j) η₀ ((2:ℝ)^(-(((M j:ℝ)*D j^(2*exponent d k))*smoothR (M j)^t))) y) ex.1
  · exact step power E₀ K₀ C₀ ηWeight accuracy cGrid
      (fun S y => Four S (D j) (b j) (M j) y) ex.2

#print axioms fixedGridComparison
end Q484.Mixed
