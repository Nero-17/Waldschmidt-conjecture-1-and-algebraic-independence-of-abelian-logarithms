import Mathlib.MeasureTheory.Measure.Restrict

namespace Q484.Projection
open MeasureTheory Filter

/- N6Kodaira 在 N6AtlasMeasureGlue 的每个可测片 W 上调用本引理。
   由原图和逆图给出 e、p、U、Ω 及双逆和可测性，取实际体积 μ、ν。
   inverse 必须来自独立的逆图局部体积公式，不能使用依赖正向推前的结论。
   此方向只使用 Ω 上的右逆，保留其余图条件供原图接口核对。 -/
theorem n6AtlasInversePush {X V : Type*} [MeasurableSpace X] [MeasurableSpace V]
    (μ : Measure X) (ν : Measure V) (U : Set X) (Ω : Set V)
    (_hU : MeasurableSet U) (_hΩ : MeasurableSet Ω)
    (e : X → V) (p : V → X) (he : Measurable e) (hp : Measurable p)
    (_to : Set.MapsTo e U Ω) (_back : Set.MapsTo p Ω U)
    (_left : ∀ x ∈ U, p (e x) = x) (right : ∀ z ∈ Ω, e (p z) = z)
    (W : Set V) (hW : MeasurableSet W) (sub : W ⊆ Ω)
    (inverse : (ν.restrict W).map p = μ.restrict (U ∩ e ⁻¹' W)) :
    ((μ.restrict U).map e).restrict W = ν.restrict W := by
  have same : e ∘ p =ᵐ[ν.restrict W] id := by
    filter_upwards [ae_restrict_mem hW] with z hz
    exact right z (sub hz)
  rw [Measure.restrict_map he hW, Measure.restrict_restrict (he hW),
    Set.inter_comm (e ⁻¹' W) U, ← inverse, Measure.map_map he hp,
    Measure.map_congr same, Measure.map_id]

#print axioms n6AtlasInversePush
end Q484.Projection
