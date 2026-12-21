import Mathlib

namespace Q484.N5Rect

open Module

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [AddCommGroup W] [Module K W]

theorem common_kernel_rank_loss (S : Submodule K V) (f : V →ₗ[K] W)
    (h : S ≤ LinearMap.ker f) :
    finrank K (LinearMap.range f) + finrank K S ≤ finrank K V := by
  calc
    _ ≤ finrank K (LinearMap.range f) + finrank K (LinearMap.ker f) :=
      add_le_add le_rfl (Submodule.finrank_mono h)
    _ = _ := f.finrank_range_add_finrank_ker

theorem quotient_rank_loss (S : Submodule K V) (g : (V ⧸ S) →ₗ[K] W) :
    finrank K (LinearMap.range (g.comp S.mkQ)) + finrank K S ≤ finrank K V := by
  apply common_kernel_rank_loss
  intro x hx
  have h : x ∈ LinearMap.ker S.mkQ := by
    rw [Submodule.ker_mkQ]
    exact hx
  rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mem_ker.mp h, map_zero]

end Q484.N5Rect
