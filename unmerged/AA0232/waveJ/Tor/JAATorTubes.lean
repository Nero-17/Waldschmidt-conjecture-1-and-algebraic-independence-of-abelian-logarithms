import JVTorNorm
open MeasureTheory
open scoped NNReal
namespace Q484.Local

theorem fwTubeShift {X E : Type} [PseudoMetricSpace X] [SeminormedAddCommGroup E]
    (f : X → E) {K : ℝ≥0} (h : LipschitzWith K f)
    {D a η : ℝ} {x y : X} (hx : ‖f x‖ ≤ a * η) (hy : dist y x ≤ D * η) :
    ‖f y‖ ≤ (a + (K : ℝ) * D) * η := by
  have hnorm : ‖f y - f x‖ ≤ (K : ℝ) * (D * η) := by
    rw [← dist_eq_norm]
    exact (h.dist_le_mul y x).trans (mul_le_mul_of_nonneg_left hy K.property)
  have hd := (norm_sub_norm_le (f y) (f x)).trans hnorm
  rw [add_mul, mul_assoc]
  linarith

theorem fwTwoTubeCost {X E F : Type} [PseudoMetricSpace X] [MeasurableSpace X]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (mass : Measure X) [IsFiniteMeasure mass] (f : X → E) (g : X → F)
    {K L : ℝ≥0} (hf : LipschitzWith K f) (hg : LipschitzWith L g)
    {D a b η A B ε δ : ℝ}
    (hv : ∀ t : ℝ, 0 < t → (mass {x | ‖f x‖ ≤ t}).toReal ≤ A * t ^ ε)
    (hw : ∀ t : ℝ, 0 < t → (mass {x | ‖g x‖ ≤ t}).toReal ≤ B * t ^ δ)
    (ha : 0 < (a + (K : ℝ) * D) * η)
    (hb : 0 < (b + (L : ℝ) * D) * η) :
    (mass {y | ∃ x, dist y x ≤ D * η ∧ (‖f x‖ ≤ a * η ∨ ‖g x‖ ≤ b * η)}).toReal ≤
      A * ((a + (K : ℝ) * D) * η) ^ ε + B * ((b + (L : ℝ) * D) * η) ^ δ := by
  have hs : {y | ∃ x, dist y x ≤ D * η ∧ (‖f x‖ ≤ a * η ∨ ‖g x‖ ≤ b * η)} ⊆
      {y | ‖f y‖ ≤ (a + (K : ℝ) * D) * η} ∪ {y | ‖g y‖ ≤ (b + (L : ℝ) * D) * η} := by
    rintro y ⟨x, hxy, hx | hx⟩
    · exact Or.inl (fwTubeShift f hf hx hxy)
    · exact Or.inr (fwTubeShift g hg hx hxy)
  refine (ENNReal.toReal_mono (measure_ne_top mass _) (measure_mono hs)).trans ?_
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨measure_ne_top mass _, measure_ne_top mass _⟩) (measure_union_le _ _)).trans ?_
  rw [ENNReal.toReal_add (measure_ne_top mass _) (measure_ne_top mass _)]
  exact add_le_add (hv _ ha) (hw _ hb)
end Q484.Local
