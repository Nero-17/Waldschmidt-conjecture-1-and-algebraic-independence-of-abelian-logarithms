import Q484.HeightGrid.OrbitRamification
namespace Q484.Height
open Q484.Upper
open Q484.Main Q484.Stopping Q484.Quant Q484.Spectral Q484.Readout Q484.Criterion
open Q484.Scales Q484.Smooth Real NumberField Finset
open scoped NumberField Classical

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

open Q484.Tensor Q484.Compression

open Filter
open Q484.Division

theorem nodes_of_ramification {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k₁ b : ℕ} (hk : 2 ≤ k₁) (hb₀ : 0 < b)
    {a C₀ E₀ T₀ E₁ : ℝ} (ha₀ : 0 < a) (hC₀ : 1 ≤ C₀)
    (hT₀ : C₀+1 < T₀) (hE₀ : C₀ ≤ E₀) (hE₁ : 2 ≤ E₁)
    (F : Type) [Field F] [NumberField F]
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (d c : ℕ) :
    ∀ᶠ j in atTop,
    let m₂ := seq j
    let D := deg j
    let modulus := m₂^k₁
    ∀ {K : Type} [Field K] [NumberField K]
    [Algebra F K] [IsScalarTower ℚ F K]
    [FiniteDimensional F K] [IsGalois F K] [Fintype (K ≃ₐ[F] K)]
    {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ) (pool : Finset ℕ)
    [∀ l : ↥pool, Fact l.val.Prime] {aux : ℕ} [NeZero modulus]
    (haux : aux ∣ modulus) (hdv : ∀ l : ↥pool, l.val ∣ modulus)
    (eqns : Set (κ → ℤ))
    (comp : ∀ l : ↥pool, Submodule (ZMod l.val) (κ → ZMod l.val))
    (hc : ∀ l : ↥pool, IsCompl (reducedEquationLattice l.val eqns) (comp l))
    (act : (K ≃ₐ[F] K) →* CoordinateAut κ modulus) (r y : ℕ)
    (z : ∀ l : ↥pool, comp l →ₗ[ZMod l.val] reducedEquationLattice l.val eqns)
    (hr : 0 < r) (hy : 0 < y) (hpool : ∀ l ∈ pool, y ≤ l)
    (degree : Module.finrank F K ≤ modulus^d)
    (unram : unramifiedOutside F K (S ∪ modulus.primeFactors))
    (different : fwDifferentBound F K (S ∪ modulus.primeFactors))
    (charts : ∀ (C : ℝ) (E : ℕ), (Module.finrank ℚ K : ℝ) + Q484.Division.rootDiscr K ≤ C * (m₂:ℝ)^E →
      OrbitCharts k₁ b a C₀ E₀ T₀ E₁ C E c m₂ D e pool haux hdv eqns comp hc act r y z),
    Nonempty (NodeOrbitData e pool haux hdv eqns comp hc act r y z ((D : ℝ)^(-a))) := by
  filter_upwards [nodes_of_orbitCharts scale hk hb₀ ha₀ hC₀ hT₀ hE₀ hE₁
    (divisionBoundConstant F S) (k₁*(d+1)) c] with j hj
  intro m₂ D modulus K _ _ _ _ _ _ _ κ _ _ e pool _ aux _ haux hdv eqns comp hc act r y z hr hy hpool degree unram different charts
  exact hj e pool haux hdv eqns comp hc act r y z hr hy hpool
    (orbitCharts_of_ramification k₁ b a C₀ E₀ T₀ E₁ c m₂ D e pool haux hdv eqns comp hc
      act r y z S hS d degree unram different charts)

end Q484.Height
