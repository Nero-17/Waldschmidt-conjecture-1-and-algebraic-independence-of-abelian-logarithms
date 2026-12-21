import Mathlib

namespace Q484.N4Trace

variable {ι : Type*} (s : Finset ι) (w : ι → ℝ)

theorem weightLowerOfPlace {b : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    {i : ι} (hi : i ∈ s) (h : b ≤ w i) : b ≤ ∑ j ∈ s, w j :=
  h.trans (Finset.single_le_sum hw hi)

theorem weightLowerOfSubset {b : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    {t : Finset ι} (ht : t ⊆ s) (h : b ≤ ∑ j ∈ t, w j) : b ≤ ∑ j ∈ s, w j :=
  h.trans (Finset.sum_le_sum_of_subset_of_nonneg ht (fun i hi _ => hw i hi))

theorem weightLowerOfAll {b : ℝ} (h : ∀ i ∈ s, b ≤ w i) :
    (s.card : ℝ) * b ≤ ∑ j ∈ s, w j := by
  simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum h

theorem weightLowerOfJoint {b : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (h : (∃ i ∈ s, b ≤ w i) ∨ (∃ t : Finset ι, t ⊆ s ∧ b ≤ ∑ j ∈ t, w j)) :
    b ≤ ∑ j ∈ s, w j := by
  rcases h with ⟨i, hi, h⟩ | ⟨t, ht, h⟩
  · exact weightLowerOfPlace s w hw hi h
  · exact weightLowerOfSubset s w hw ht h

end Q484.N4Trace
