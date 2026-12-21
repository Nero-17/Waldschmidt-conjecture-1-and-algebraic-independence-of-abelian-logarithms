import JAATorGrid
import JAATorTubes

open MeasureTheory
open scoped NNReal

namespace Q484.Local

theorem fwGridDistance {n d : ℕ} {η : ℝ} (hn : 1 / (n : ℝ) ≤ η)
    (x a : Fin d → ℝ) (k : Fin d → Fin n)
    (h : ∀ i, |x i - (a i + (k i : ℝ) / n)| ≤ 1 / (2 * (n : ℝ))) :
    Real.sqrt (∑ i, (x i - (a i + (k i : ℝ) / n)) ^ 2) ≤
      (Real.sqrt d / 2) * η := by
  refine (JAATorGrid.radius x a k h).trans ?_
  calc
    _ = (Real.sqrt d / 2) * (1 / (n : ℝ)) := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hn (by positivity)

theorem fwJointGridCost {X E F : Type} [PseudoMetricSpace X] [MeasurableSpace X]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (mass : Measure X) [IsFiniteMeasure mass] (f : X → E) (g : X → F)
    {K L : ℝ≥0} (hf : LipschitzWith K f) (hg : LipschitzWith L g)
    {D a b η A B ε δ : ℝ} {d : ℕ}
    (hv : ∀ t : ℝ, 0 < t → (mass {x | ‖f x‖ ≤ t}).toReal ≤ A * t ^ ε)
    (hw : ∀ t : ℝ, 0 < t → (mass {x | ‖g x‖ ≤ t}).toReal ≤ B * t ^ δ)
    (ha : 0 < (a + (K : ℝ) * (Real.sqrt d / 2 + D)) * η)
    (hb : 0 < (b + (L : ℝ) * (Real.sqrt d / 2 + D)) * η) :
    (mass {y | ∃ z x, dist y z ≤ Real.sqrt d / 2 * η ∧ dist z x ≤ D * η ∧
      (‖f x‖ ≤ a * η ∨ ‖g x‖ ≤ b * η)}).toReal ≤
      A * ((a + (K : ℝ) * (Real.sqrt d / 2 + D)) * η) ^ ε +
      B * ((b + (L : ℝ) * (Real.sqrt d / 2 + D)) * η) ^ δ := by
  refine le_trans ?_ (fwTwoTubeCost mass f g hf hg (D := Real.sqrt d / 2 + D)
    (a := a) (b := b) (η := η) hv hw ha hb)
  apply ENNReal.toReal_mono (measure_ne_top mass _)
  apply measure_mono
  rintro y ⟨z, x, hy, hz, hx⟩
  refine ⟨x, ?_, hx⟩
  rw [add_mul]
  exact (dist_triangle y z x).trans (add_le_add hy hz)

end Q484.Local
