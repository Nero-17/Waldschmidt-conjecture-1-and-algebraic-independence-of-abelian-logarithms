import JActualAppStationWire
import JActualAppZeroSum
import JGeodesicBound1625
namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Q484.Perimeter Q484.OneEquation Real
open scoped Classical
set_option maxHeartbeats 1800000

theorem stationGeodesic1751 (extension : atg33Placement25) (comparison : atg34Comparison25)
    {S I : Type} [Fintype S] (p : S → ℝ × ℝ) (D : S → Type) [∀ j, Fintype (D j)]
    (Z : (∀ j, D j) → ℂ) (s : Finset I) (x y : I → ℝ × ℝ)
    (ℓ budget : I → ℝ) (η U w t γ C overhead : ℝ)
    (hU : 1 ≤ U) (hη : ∀ i ∈ s, 2*η ≤ ℓ i)
    (left : ∀ i ∈ s, |(x i).2| ≤ η) (right : ∀ i ∈ s, |(y i).2| ≤ η)
    (step : ∀ i ∈ s, cartesianLength (x i) (y i) ≤ ℓ i)
    (length : ∑ i ∈ s, ℓ i ≤ U)
    (d : I → Fin 4 → Type) [∀ i j, Fintype (d i j)]
    (V W : ∀ i, (∀ j, d i j) → ℂ)
    (wire : overhead + ∑ i ∈ s, budget i ≤ w-t*γ/2+C*U) :
    let sites := fun i => ![x i,y i,((x i).1,0),((y i).1,0)]
    (∀ f : ProbeImage, targetImages completeOrdinaryTargetsN6 f →
      (∀ i ∈ s, f.cost (Fin 4) (sites i) (d i) (V i) ≤ budget i) ∧
      (∀ i ∈ s, f.cost (Fin 4) (sites i) (d i) (W i) ≤ budget i - 350*ℓ i*logb 2 U) ∧
      f.cost S p D Z ≤ overhead + ∑ i ∈ s, f.cost (Fin 4) (sites i) (d i) (V i + W i)) →
    geodesicCostBound p D Z (w-t*γ/2+(C+2)*U) := by
  intro sites h
  apply (geodesicCostBound_iff extension comparison p D Z _).mpr
  intro f hf
  obtain ⟨hm,hc,hZ⟩ := h f hf
  exact actualStationWire29 s x y ℓ η U w t γ C hU hη left right step length f hf
    (fun i => f.cost (Fin 4) (sites i) (d i) (V i))
    (fun i => f.cost (Fin 4) (sites i) (d i) (W i))
    (fun i => f.cost (Fin 4) (sites i) (d i) (V i + W i))
    budget _ overhead hm hc
    (fun i _ => actualZeroSum29 f hf (sites i) (d i) (V i) (W i))
    (fun i _ => actualPositiveSum29 f hf (sites i) (d i) (V i) (W i))
    hZ wire

#print axioms stationGeodesic1751
end Q484.Spectral
