import JActualGridStations
import N5RectRank
namespace Q484.Tensor
open Module
theorem fixedTensor_station_factor_rank
    {K E F G T ι κ : Type*} [Field K]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup F] [Module K F] [AddCommGroup G] [Module K G]
    (tensor : T) (A : T → ι → E →ₗ[K] F) (B : T → κ → E →ₗ[K] G)
    (s : Set E) (hA : ∀ x ∈ s, ∀ i, A tensor i x = 0)
    (hB : ∀ x ∈ s, ∀ j, B tensor j x = 0) :
    ∃ f : (E ⧸ Submodule.span K s) →ₗ[K] ((ι → F) × (κ → G)),
      f.comp (Submodule.span K s).mkQ = (LinearMap.pi (A tensor)).prod (LinearMap.pi (B tensor)) ∧
      finrank K (LinearMap.range ((LinearMap.pi (A tensor)).prod (LinearMap.pi (B tensor)))) +
        finrank K (Submodule.span K s) ≤ finrank K E := by
  obtain ⟨f, hf, _⟩ := rectStackSpan_factor (A tensor) (B tensor) s hA hB
  have h := Q484.N5Rect.quotient_rank_loss (Submodule.span K s) f
  rw [hf] at h
  exact ⟨f, hf, h⟩
end Q484.Tensor
