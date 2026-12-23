import Q484Recovery060
import Q484Recovery064
import JActualAppStations
namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Q484.Perimeter Q484.OneEquation Real
open scoped Classical
set_option maxHeartbeats 1800000

theorem recovery061_U29_four {ι : Type} (s : Finset ι)
    (x y : ι → ℝ × ℝ) (ℓ : ι → ℝ) (η U w t γ C : ℝ)
    (hU : 1 ≤ U) (hη : ∀ i ∈ s, 2*η ≤ ℓ i)
    (left : ∀ i ∈ s, |(x i).2| ≤ η) (right : ∀ i ∈ s, |(y i).2| ≤ η)
    (step : ∀ i ∈ s, cartesianLength (x i) (y i) ≤ ℓ i)
    (length : ∑ i ∈ s, ℓ i ≤ U)
    (f : ProbeImage) (hf : targetImages completeOrdinaryTargetsN6 f)
    (D : ι → Fin 4 → Type) [∀ i j, Fintype (D i j)]
    (V W₀ W₁ : ∀ i, (∀ j, D i j) → ℂ)
    (budget : ι → ℝ) (total overhead : ℝ) :
    let p := fun i => ![x i,y i,((x i).1,0),((y i).1,0)]
    let price := fun i => f.cost (Fin 4) (p i) (D i) (V i + (W₀ i + W₁ i))
    (∀ i ∈ s, f.cost (Fin 4) (p i) (D i) (V i) ≤ budget i) →
    (∀ i ∈ s, f.cost (Fin 4) (p i) (D i) (W₀ i + W₁ i) ≤ budget i - 350*ℓ i*logb 2 U) →
    total ≤ overhead + ∑ i ∈ s, price i →
    overhead + ∑ i ∈ s, budget i ≤ w-t*γ/2+C*U →
    total ≤ w-t*γ/2+(C+2)*U := by
  intro p price hm hc contract wire
  have scale (i : ι) (hi : i ∈ s) :=
    recovery060_four f hf (x i) (y i) (ℓ i) η (step i hi) (left i hi) (right i hi) (hη i hi)
  have splitPrice (i : ι) (hi : i ∈ s) :=
    recovery064_four_step f hf (p i) (D i) (V i) (W₀ i + W₁ i) (budget i) (ℓ i) U hU
      ((show 0 ≤ cartesianLength (x i) (y i) from Real.sqrt_nonneg _).trans (step i hi))
      (hm i hi) (hc i hi)
  exact actualStationCost29 s x y ℓ η U w t γ C hU hη left right step length f
    (fun i => fourPrice29 f (x i) (y i)) (fun i => price i-budget i) total
    (fun i hi => (scale i hi).1) (fun i hi => (scale i hi).2.1)
    (fun i hi => (splitPrice i hi).2.1) (fun i hi => (splitPrice i hi).2.2)
    (actualStepSum29 s price budget total overhead w t γ C U contract wire)

end Q484.Spectral
