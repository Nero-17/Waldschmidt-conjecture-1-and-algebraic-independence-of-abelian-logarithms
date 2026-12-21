import JZAppRho
import Q484.Tensor.ProbeOriginalData

namespace Q484.Crystal.NeroFirstCopy
open Q484.Tensor
open scoped Classical

theorem sharedIndicatorNorm {S J : Type} [Fintype S] [Fintype J]
    (support : J → Set S) (A : J → Type) [∀ j, Fintype (A j)]
    (ha : ∀ j, 0 < Fintype.card (A j))
    (D : S → Type) [∀ i, Fintype (D i)]
    (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j)) :
    1 ≤ (Fintype.card (∀ i, D i) : ℝ) ∧
      originalIndicator support A D read ≠ 0 ∧
      1 ≤ Real.sqrt (∑ z, originalIndicator support A D read z ^ 2) := by
  obtain ⟨hc, z, a, hz⟩ := original_shared_entry25 support A ha D read
  refine ⟨hc, unit_entry_frobenius25 (originalIndicator support A D read) z ?_⟩
  unfold originalIndicator
  exact if_pos ⟨a, hz⟩

end Q484.Crystal.NeroFirstCopy