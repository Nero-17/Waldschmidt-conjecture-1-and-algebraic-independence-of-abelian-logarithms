import Mathlib

open MeasureTheory
namespace Q484.PackSeven

/- N6Kodaira, TeX 854. For n6AtlasAdjoint.pair and pairD apply this
identity to the global pairing densities with first input L k u and
D i (L k u), respectively, and then take Complex.re. The geometric
construction must identify the global inner product, supply the actual
restricted pushforward, prove vanishing off U for both densities, and
verify the weighted frame formula and measurability on the chart. -/
theorem n6AtlasPairTransport {X V : Type*} [MeasurableSpace X] [MeasurableSpace V]
    (μ : Measure X) (μ₀ : Measure V) (U : Set X) (Ω : Set V)
    (hU : MeasurableSet U) (e : X → V) (he : Measurable e)
    (push : (μ.restrict U).map e = μ₀.restrict Ω)
    (g : X → ℂ) (G : V → ℂ) (outside : ∀ x ∉ U, g x = 0)
    (hG : AEStronglyMeasurable G (μ₀.restrict Ω))
    (inside : ∀ x ∈ U, g x = G (e x)) :
    (∫ x, g x ∂μ) = ∫ y in Ω, G y ∂μ₀ := by
  have eq : g = U.indicator (fun x => G (e x)) := by
    funext x
    by_cases hx : x ∈ U
    · exact (inside x hx).trans (Set.indicator_of_mem hx (fun x => G (e x))).symm
    · exact (outside x hx).trans (Set.indicator_of_notMem hx (fun x => G (e x))).symm
  have hm : AEStronglyMeasurable G ((μ.restrict U).map e) := push.symm ▸ hG
  rw [eq, integral_indicator hU, ← push]
  exact (integral_map he.aemeasurable hm).symm

#print axioms n6AtlasPairTransport
end Q484.PackSeven
