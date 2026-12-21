import Mathlib

namespace Q484.End48

open Module

variable {V W U : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [FiniteDimensional (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]
  [AddCommGroup U] [Module (ZMod 2) U]

theorem two_le_image_rank (f : V →ₗ[ZMod 2] W) (x : Fin 2 → V)
    (h : LinearIndependent (ZMod 2) (fun i => f (x i))) :
    2 ≤ finrank (ZMod 2) (LinearMap.range f) := by
  have hi : LinearIndependent (ZMod 2) (fun i => f.rangeRestrict (x i)) := by
    apply LinearIndependent.of_comp (LinearMap.range f).subtype
    exact h
  simpa using hi.fintype_card_le_finrank

theorem norm_kernel_rank_le_two (N : V →ₗ[ZMod 2] W)
    (hd : finrank (ZMod 2) V ≤ 4) (x : Fin 2 → V)
    (hx : LinearIndependent (ZMod 2) (fun i => N (x i))) :
    finrank (ZMod 2) (LinearMap.ker N) ≤ 2 := by
  have := two_le_image_rank N x hx
  have hr := N.finrank_range_add_finrank_ker
  omega

theorem norm_kernel_localization_injective (N : V →ₗ[ZMod 2] W)
    (hd : finrank (ZMod 2) V ≤ 4) (x : Fin 2 → V)
    (hx : LinearIndependent (ZMod 2) (fun i => N (x i)))
    (loc : LinearMap.ker N →ₗ[ZMod 2] U) (units : Fin 2 → LinearMap.ker N)
    (hu : LinearIndependent (ZMod 2) (fun i => loc (units i))) :
    Function.Injective loc := by
  have hd' := norm_kernel_rank_le_two N hd x hx
  have hl := two_le_image_rank loc units hu
  have hr := loc.finrank_range_add_finrank_ker
  have hz : finrank (ZMod 2) (LinearMap.ker loc) = 0 := by omega
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hz)

end Q484.End48
