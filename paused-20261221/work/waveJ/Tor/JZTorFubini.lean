import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory
open scoped ENNReal

namespace Q484.JZTorFubini

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem fiber_bound (μ : Measure X) (ν : Measure Y) [SFinite ν]
    {s : Set (X × Y)} (hs : MeasurableSet s) (b : ℝ≥0∞)
    (h : ∀ x, ν (Prod.mk x ⁻¹' s) ≤ b) :
    (μ.prod ν) s ≤ b * μ Set.univ := by
  rw [Measure.prod_apply hs]
  calc
    _ ≤ ∫⁻ _ : X, b ∂μ := lintegral_mono h
    _ = _ := lintegral_const b

theorem section_threshold (μ : Measure X) (ν : Measure Y) [SFinite ν]
    (f : X × Y → ℝ) (hf : Measurable f) (N : ℕ) (C decay : ℝ≥0∞)
    (h : ∀ x, ν {y | f (x, y) < 1 / (N : ℝ)} ≤ C * decay) :
    (μ.prod ν) {p | f p < 1 / (N : ℝ)} ≤ C * decay * μ Set.univ := by
  exact fiber_bound μ ν (measurableSet_lt hf measurable_const) (C * decay) h

end Q484.JZTorFubini
