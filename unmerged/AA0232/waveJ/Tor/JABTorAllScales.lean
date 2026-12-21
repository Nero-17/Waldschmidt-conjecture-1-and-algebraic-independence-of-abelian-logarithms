import JAATorCompact
import JXTorLocal
open MeasureTheory
namespace Q484.Local

theorem fwSectionAllScales {X I : Type} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] [MeasurableSpace X] (mass : Measure X) [IsProbabilityMeasure mass]
    (V : I → Set X) (hv : ∀ i, IsOpen (V i)) (cover : ∀ x, ∃ i, x ∈ V i)
    (height : X → ℝ) (ε C : I → ℝ) (he : ∀ i, 0 < ε i) (hc : ∀ i, 0 ≤ C i)
    (localBound : ∀ i, ∀ t : ℝ, 0 < t → t ≤ 1 →
      (mass ({x | height x ≤ t} ∩ V i)).toReal ≤ C i * t ^ (ε i)) :
    ∃ a D : ℝ, 0 < a ∧ 0 ≤ D ∧ ∀ t : ℝ, 0 < t →
      (mass {x | height x ≤ t}).toReal ≤ D * t ^ a := by
  obtain ⟨a, D, ha, hD, hsmall⟩ := fwFixedSectionRate mass Set.univ isCompact_univ
    Set.univ_nonempty V hv (fun x _ => cover x) height ε C he hc (by
      intro i t ht ht1
      simpa only [Set.mem_univ, true_and] using localBound i t ht ht1)
  refine ⟨a, D + ((1 : ℝ) ^ a)⁻¹, ha, by positivity, ?_⟩
  apply fwExtendPower (fun t => (mass {x | height x ≤ t}).toReal) D a 1 hD ha.le zero_lt_one
  · intro t _
    have h := ENNReal.toReal_mono (measure_ne_top mass Set.univ)
      (measure_mono (Set.subset_univ {x | height x ≤ t}))
    simpa using h
  · intro t ht ht1
    simpa only [Set.mem_univ, true_and] using hsmall t ht ht1

end Q484.Local
