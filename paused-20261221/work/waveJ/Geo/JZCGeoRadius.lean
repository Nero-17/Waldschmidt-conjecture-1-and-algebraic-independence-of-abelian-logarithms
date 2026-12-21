import JSGeoSigned

namespace Q484.Refs25
theorem JZCGeo_selected_drop {ι : Type*} (s t : Finset ι) (hst : s ⊆ t)
    (m b n e : ι → ℤ) (w : ι → ℝ)
    (hw : ∀ i ∈ t, 0 ≤ w i) (hne : ∀ i ∈ t, 0 ≤ n i * e i)
    (hb : ∀ i ∈ s, b i ≤ m i - n i * e i) :
    ∑ i ∈ s, w i * ((n i * e i : ℤ) : ℝ) ≤
      ∑ i ∈ t, w i * ((max (m i) (b i) - max (m i - n i * e i) (b i) : ℤ) : ℝ) := by
  calc
    _ = ∑ i ∈ s, w i * ((max (m i) (b i) - max (m i - n i * e i) (b i) : ℤ) : ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      have h := hb i hi
      have h' := hne i (hst hi)
      rw [show max (m i) (b i) - max (m i - n i * e i) (b i) = n i * e i by omega]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hst
      intro i hi _
      apply mul_nonneg (hw i hi)
      have h := hne i hi
      exact Int.cast_nonneg (by omega)

theorem JZCGeo_clipped :
    max (5 : ℤ) 4 - max (5 - 3 * 1) 4 < 3 * 1 := by decide
#print axioms JZCGeo_selected_drop
end Q484.Refs25
