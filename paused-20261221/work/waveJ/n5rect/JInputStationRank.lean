import N5RectShared
import JPack1431StationRank
namespace Q484.Tensor
open Module
theorem sharedTensor_station_rank {K V W T ι : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [AddCommGroup T] [Module K T]
    (box : Submodule K V) (tensor : T)
    (station : Bool → ι → T →ₗ[K] (V →ₗ[K] W)) :
    ∃ S : Submodule K V, S ≤ box ∧
      (∀ x, x ∈ S ↔ x ∈ box ∧ ∀ b i, station b i tensor x = 0) ∧
      finrank K (LinearMap.range
        ((LinearMap.pi (fun i => station false i tensor)).prod
          (LinearMap.pi (fun i => station true i tensor)))) +
        finrank K S ≤ finrank K V := by
  obtain ⟨S,hS,hmem,_⟩ := Q484.N5Rect.sharedTensorQuotient box tensor station
  refine ⟨S,hS,hmem,?_⟩
  obtain ⟨_,_,hrank⟩ := fixedTensor_station_factor_rank tensor
    (fun t i => station false i t) (fun t i => station true i t) (S : Set V)
    (fun x hx i => ((hmem x).mp hx).2 false i)
    (fun x hx i => ((hmem x).mp hx).2 true i)
  have hspan : Submodule.span K (S : Set V) = S := by
    apply le_antisymm
    · exact Submodule.span_le.mpr (fun _ hx => hx)
    · intro x hx
      exact Submodule.subset_span hx
  rw [hspan] at hrank
  exact hrank
end Q484.Tensor
