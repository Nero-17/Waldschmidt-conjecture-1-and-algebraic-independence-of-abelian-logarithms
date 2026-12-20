import Q484.MixedFull.MarkedTorusGridBox
namespace Q484.QuantTheta
open Q484.Mixed Q484.Local Q484.Division
open Q484.CompareFull Q484.Main
open Q484.TraceNext Q484.OnePlaceFull
open Q484.TraceComplex
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Matrix Classical NumberField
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
variable {I₁ T₂ L₀ : Type} [Fintype I₁] [Fintype T₂] [DecidableEq I₁] [DecidableEq T₂] [Nonempty (I₁ ⊕ T₂)]
    [NormedField L₀] [CharZero L₀] [IsUltrametricDist L₀] {r t : ℕ} {E : ℝ} {x₀ : (I₁ ⊕ T₂) → L₀}

open Q484.OneEquation Q484.ChartPhysical Q484.FourierCut Q484.Arch
set_option linter.unusedVariables false
open Topology
def AnalyticRow {F A U₁ T₁ : Type} [Field F] [Fintype A] [DecidableEq A] [Fintype U₁] [Fintype T₁]
    {d N : ℕ} [NeZero N] (J m ℓ R : ℕ) (τ : F →+* ℂ) (x : (U₁ ⊕ T₁) → F)
    (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ) (M : Matrix (Fin d) (Fin d) ℂ)
    (e : Multiplicative (Fin d → ZMod N) ≃ A) (s : Equiv.Perm A)
    (P : A → (Fin d → ℕ) → MvPolynomial (U₁ ⊕ T₁) F)
    (row : A → ℕ) (ζ : A → T₁ → Fˣ) (a : T₁ → ℤ) (t : Fin d)
    (w : Fin d → F) (order : ℕ) (ε W : ℝ) : Prop :=
    ∃ (V : Matrix (Fin d) (Fin d) ℂ) (perm : Equiv.Perm A) (flat : A → Fin d → Fin N)
      (s₀ L₀ : (Fin d → ℂ) →L[ℂ] ℂ) (chart cut : Finset A)
      (Ω : Set (Fin d → ℝ)) (η : ℝ) (H bits : ℕ) (f : (Fin d → ℂ) → ℂ),
    V * M = 1 ∧
    (∀ y, flat (perm (s (e y))) = residuePoint (g.val.mulVec y.toAdd)) ∧
    chart.card * R^40 ≤ Fintype.card A ∧ cut.card * R^40 ≤ Fintype.card A ∧
    retainedJets Ω η ℓ H bits J (symbolDirections M)
      (f * markedTorusSymbol s₀ L₀ (∑ r, (a r : ℂ) * τ (x (.inr r))) order) ∧
    (∀ i, s₀ (symbolDirections M i) = if i=t then 1 else 0) ∧
    (∀ i, L₀ (symbolDirections M i) =
      τ (w i) - if i=t then ∑ r, (a r : ℂ) * τ (x (.inr r)) else 0) ∧
    (Fintype.card (JetIndex d J × Multiplicative (Fin d → ZMod N)):ℝ)*(1/2:ℝ)^bits ≤ ε ∧
    (2*(m:ℝ)^2+1)^d * 2^H ≤ W ∧
    (∀ y ∉ cut, 3 * η ≤ Metric.infDist (gridPoint (flat y)) Ωᶜ) ∧
    (∀ y ∉ chart, 3 * η ≤ Metric.infDist (gridPoint (flat (perm y))) Ωᶜ →
      let c := fun j => (gridPoint (flat (perm y)) j : ℂ)
      s₀ c = (row y : ℂ) / N ∧ Complex.exp (L₀ c) = ∏ i, τ (ζ y i : F) ^ a i ∧
      AnalyticAt ℂ f c ∧
      (∀ᶠ z in 𝓝 (0 : Fin d → ℂ), HasSum (fun k => τ (MvPolynomial.eval x (P y k)) * ∏ i, z i ^ k i)
        (f (c + ∑ i, z i • symbolDirections M i))))

end Q484.QuantTheta
