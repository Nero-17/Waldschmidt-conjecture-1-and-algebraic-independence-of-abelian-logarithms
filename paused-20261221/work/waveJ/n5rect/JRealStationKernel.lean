import JPack1431StationRank
namespace Q484.Tensor
open Module
variable {K E V F G ι κ : Type*} [Field K]
  [AddCommGroup E] [Module K E] [AddCommGroup V] [Module K V]
  [AddCommGroup F] [Module K F] [AddCommGroup G] [Module K G]

theorem fixedTensor_station_ker_eq
    (tensor : E →ₗ[K] V) (a : ι → V →ₗ[K] F) (b : κ → V →ₗ[K] G)
    (hsep : ∀ y ∈ LinearMap.range tensor, (∀ i, a i y = 0) → (∀ j, b j y = 0) → y = 0) :
    LinearMap.ker ((LinearMap.pi (fun i => (a i).comp tensor)).prod
      (LinearMap.pi (fun j => (b j).comp tensor))) = LinearMap.ker tensor := by
  ext x
  rw [rectStackStations, LinearMap.mem_ker]
  constructor
  · rintro ⟨ha,hb⟩
    exact hsep (tensor x) ⟨x,rfl⟩ ha hb
  · intro hx
    simp [LinearMap.comp_apply, hx]

theorem fixedTensor_station_rank_eq [FiniteDimensional K E]
    (tensor : E →ₗ[K] V) (a : ι → V →ₗ[K] F) (b : κ → V →ₗ[K] G)
    (hsep : ∀ y ∈ LinearMap.range tensor, (∀ i, a i y = 0) → (∀ j, b j y = 0) → y = 0) :
    finrank K (LinearMap.range ((LinearMap.pi (fun i => (a i).comp tensor)).prod
      (LinearMap.pi (fun j => (b j).comp tensor)))) = finrank K (LinearMap.range tensor) := by
  have h := LinearMap.finrank_range_add_finrank_ker
    ((LinearMap.pi (fun i => (a i).comp tensor)).prod
      (LinearMap.pi (fun j => (b j).comp tensor)))
  rw [fixedTensor_station_ker_eq tensor a b hsep] at h
  exact Nat.add_right_cancel (h.trans tensor.finrank_range_add_finrank_ker.symm)
end Q484.Tensor
