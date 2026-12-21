import JRealStationKernel
namespace Q484.Tensor
open Module
theorem fixedTensor_restrictedRows_rank_eq {K E D ι κ : Type*} [Field K]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (tensor : E →ₗ[K] (D → K)) (rowsA : ι → D) (rowsB : κ → D)
    (hoff : ∀ x d, d ∉ Set.range rowsA → d ∉ Set.range rowsB → tensor x d = 0) :
    finrank K (LinearMap.range
      ((LinearMap.pi (fun i => (LinearMap.proj (rowsA i) : (D → K) →ₗ[K] K).comp tensor)).prod
        (LinearMap.pi (fun j => (LinearMap.proj (rowsB j) : (D → K) →ₗ[K] K).comp tensor)))) =
      finrank K (LinearMap.range tensor) := by
  classical
  let a : ι → (D → K) →ₗ[K] K := fun i => LinearMap.proj (rowsA i)
  let b : κ → (D → K) →ₗ[K] K := fun j => LinearMap.proj (rowsB j)
  apply fixedTensor_station_rank_eq tensor a b
  rintro y ⟨x,rfl⟩ ha hb
  funext d
  change tensor x d = 0
  by_cases hA : d ∈ Set.range rowsA
  · obtain ⟨i,rfl⟩ := hA
    exact ha i
  by_cases hB : d ∈ Set.range rowsB
  · obtain ⟨j,rfl⟩ := hB
    exact hb j
  exact hoff x d hA hB
end Q484.Tensor
