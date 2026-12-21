import JZTorFubini
import JXTorDensity

open MeasureTheory
open scoped ENNReal

namespace Q484.Local

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace X] [TopologicalSpace Y]
    [BorelSpace X] [BorelSpace Y] [SecondCountableTopology X]
    [SecondCountableTopology Y]

theorem fwBoxSublevel (μ : Measure X) (ν : Measure Y) [SFinite ν]
    {V : Set X} {I : Set Y} (hv : MeasurableSet V) (hi : MeasurableSet I)
    (f : X × Y → ℝ) (hf : Continuous f) (t : ℝ) (b : ℝ≥0∞)
    (h : ∀ x ∈ V, ν (I ∩ {y | f (x,y) < t}) ≤ b) :
    (μ.prod ν) ((V ×ˢ I) ∩ {p | f p < t}) ≤ b * μ V := by
  have hs : MeasurableSet ((V ×ˢ I) ∩ {p | f p < t}) :=
    (hv.prod hi).inter (measurableSet_lt hf.measurable measurable_const)
  rw [Measure.prod_apply hs]
  calc
    _ ≤ ∫⁻ x, V.indicator (fun _ => b) x ∂μ := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ V
      · rw [Set.indicator_of_mem hx]
        refine le_trans (measure_mono ?_) (h x hx)
        intro y hy
        exact ⟨hy.1.2, hy.2⟩
      · have he : Prod.mk x ⁻¹' ((V ×ˢ I) ∩ {p | f p < t}) = ∅ := by
          ext y
          simp [hx]
        change ν (Prod.mk x ⁻¹' ((V ×ˢ I) ∩ {p | f p < t})) ≤ _
        simp only [he, measure_empty, zero_le]
    _ = b * μ V := by rw [lintegral_indicator hv]; simp

theorem fwBoxDensityThreshold (μ : Measure X) (ν : Measure Y) [SFinite ν]
    [IsFiniteMeasure (μ.prod ν)]
    {V : Set X} {I : Set Y} (hv : MeasurableSet V) (hi : MeasurableSet I)
    (f : X × Y → ℝ) (hf : Continuous f) (N : ℕ) (b : ℝ≥0∞)
    (h : ∀ x ∈ V, ν (I ∩ {y | f (x,y) < 1 / (N : ℝ)}) ≤ b)
    (hb : b ≠ ⊤) (hvfin : μ V ≠ ⊤)
    (density : X × Y → ℝ≥0∞) (D : ℝ≥0∞) (hD : D ≠ ⊤)
    (hd : ∀ᵐ p ∂(μ.prod ν).restrict ((V ×ˢ I) ∩ {p | f p < 1 / (N : ℝ)}),
      density p ≤ D) :
    (((μ.prod ν).withDensity density) ((V ×ˢ I) ∩ {p | f p < 1 / (N : ℝ)})).toReal
      ≤ D.toReal * (b * μ V).toReal := by
  apply fwSublevel_density_bound (μ.prod ν) density _
    ((hv.prod hi).inter (measurableSet_lt hf.measurable measurable_const)) D hD hd
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hb hvfin)
    (fwBoxSublevel μ ν hv hi f hf _ b h)

end Q484.Local
