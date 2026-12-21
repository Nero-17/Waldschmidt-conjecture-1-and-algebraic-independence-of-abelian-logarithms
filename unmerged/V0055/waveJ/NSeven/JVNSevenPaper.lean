import Mathlib
namespace Q484.Curve
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
theorem n7_dual_eval_injective (hd : Module.finrank K V = 1) (D : V) (hD : D ≠ 0) :
    Function.Injective (fun f : Module.Dual K V => f D) := by
  intro f g h
  change f D = g D at h
  letI : FiniteDimensional K V := FiniteDimensional.of_finrank_pos (by omega : 0 < Module.finrank K V)
  have hs : Submodule.span K {D} = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hD, hd])
  ext v
  have hv : v ∈ Submodule.span K {D} := by rw [hs]; exact Submodule.mem_top
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hv
  rw [← ha, map_smul, map_smul, h]
theorem n7_row_eval_injective {ι : Type*} (hd : Module.finrank K V = 1) (D : V) (hD : D ≠ 0) :
    Function.Injective (fun f : ι → Module.Dual K V => fun p => f p D) := by
  intro f g h
  funext p
  exact n7_dual_eval_injective hd D hD (congrFun h p)
end Q484.Curve
namespace Q484.Curve
variable {V : Type*} [AddCommGroup V]
def n7_row_eval_linear (K : Type*) [Field K] [Module K V] (ι : Type*) (D : V) :
    (ι → Module.Dual K V) →ₗ[K] (ι → K) where
  toFun f p := f p D
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
variable {K : Type*} [Field K] [Module K V]
theorem n7_row_eval_linear_injective (ι : Type*) (hd : Module.finrank K V = 1)
    (D : V) (hD : D ≠ 0) : Function.Injective (n7_row_eval_linear K ι D) :=
  n7_row_eval_injective hd D hD
end Q484.Curve