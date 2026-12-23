import JMapBridgeN6AtlasPairTransport
import JMapBridgeN6AtlasPairDensity

namespace Q484.PackSeven
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

/- N6Kodaira, TeX 842–881. At n6AtlasAdjoint use the chart k with F k,
   a k and Ω k. For pair take the first argument L k u and for pairD
   take D i (L k u), supplying the respective global vanishing off U.
   The actual inner product formula, chart pushforward, frame norm,
   representations and continuity must come from the same geometry. -/
theorem n6AtlasPairFromGlobal {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace X]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure X) (μ₀ : Measure V) (U : Set X) (Ω : Set V)
    (hU : MeasurableSet U) (e : X → V) (he : Measurable e)
    (push : (μ.restrict U).map e = μ₀.restrict Ω)
    (S : E → X → ℂ) (F : E →ₗ[ℝ] (V → ℂ))
    (r : X → ℂ) (a : V → ℝ) (M : ℕ)
    (pairing : ∀ u v, ⟪u,v⟫_ℝ = (∫ x, S u x * conj (S v x) ∂μ).re)
    (rep : ∀ u, ∀ x ∈ U, S u x = r x * F u (e x))
    (hr : ∀ x ∈ U, ‖r x‖ = a (e x) ^ M)
    (ha : Continuous a) (hF : ∀ u, Continuous (F u)) :
    ∀ u : E, (∀ x ∉ U, S u x = 0) → ∀ v : E, ⟪u,v⟫_ℝ =
      (∫ y in Ω, F u y * conj (F v y) * ((a y ^ (2*M) : ℝ) : ℂ) ∂μ₀).re := by
  intro u outside v
  rw [pairing u v]
  apply congrArg Complex.re
  exact n6AtlasPairTransport μ μ₀ U Ω hU e he push
    (fun x => S u x * conj (S v x))
    (fun y => F u y * conj (F v y) * ((a y ^ (2*M) : ℝ) : ℂ))
    (fun x hx => by rw [outside x hx, zero_mul])
    (n6AtlasPairDensityMeasurable (F u) (F v) a M (hF u) (hF v) ha μ₀ Ω)
    (n6AtlasPairDensity U e r a M (S u) (S v) (F u) (F v) hr (rep u) (rep v))

#print axioms n6AtlasPairFromGlobal
end Q484.PackSeven
