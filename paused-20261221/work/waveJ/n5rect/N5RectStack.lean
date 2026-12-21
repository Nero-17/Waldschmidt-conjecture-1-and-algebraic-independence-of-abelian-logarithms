import Mathlib

namespace Q484.Tensor

variable {R E F G : Type*} [Ring R]
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
  [AddCommGroup G] [Module R G]

theorem rectStackKer (A : E →ₗ[R] F) (B : E →ₗ[R] G) :
    LinearMap.ker (A.prod B) = LinearMap.ker A ⊓ LinearMap.ker B := by
  ext x
  rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.mem_ker]
  change (A x, B x) = ((0 : F), (0 : G)) ↔ _
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · rintro ⟨ha, hb⟩
    rw [ha, hb]

theorem rectStackStations {ι κ : Type*} (A : ι → E →ₗ[R] F)
    (B : κ → E →ₗ[R] G) (x : E) :
    x ∈ LinearMap.ker ((LinearMap.pi A).prod (LinearMap.pi B)) ↔
      (∀ i, A i x = 0) ∧ (∀ j, B j x = 0) := by
  rw [rectStackKer, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker]
  exact ⟨fun h => ⟨fun i => congrFun h.1 i, fun j => congrFun h.2 j⟩,
    fun h => ⟨funext h.1, funext h.2⟩⟩

end Q484.Tensor
