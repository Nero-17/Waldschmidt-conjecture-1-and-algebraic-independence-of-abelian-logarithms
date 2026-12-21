import JCloseStationMask
import JPack1431StationRank
namespace Q484.Tensor
open Module
theorem stationRowsMask_rank_loss {K E D ι κ : Type*} [Field K]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (tensor : E →ₗ[K] (D → K)) (rowsA : ι → D) (rowsB : κ → D)
    (s : Set E) (ha : ∀ x ∈ s, ∀ i, tensor x (rowsA i) = 0)
    (hb : ∀ x ∈ s, ∀ j, tensor x (rowsB j) = 0) :
    finrank K (LinearMap.range ((stationRowsMask rowsA rowsB).comp tensor)) +
      finrank K (Submodule.span K s) ≤ finrank K E := by
  rw [← stationRowsMask_rank_eq tensor rowsA rowsB]
  obtain ⟨_, _, h⟩ := fixedTensor_station_factor_rank (K := K) (E := E)
    (F := K) (G := K) tensor
    (fun t i => (LinearMap.proj (rowsA i) : (D → K) →ₗ[K] K).comp t)
    (fun t j => (LinearMap.proj (rowsB j) : (D → K) →ₗ[K] K).comp t)
    s ha hb
  exact h
end Q484.Tensor
