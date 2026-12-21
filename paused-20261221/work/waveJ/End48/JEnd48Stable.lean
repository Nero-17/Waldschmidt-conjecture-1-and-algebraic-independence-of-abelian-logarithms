import Mathlib

namespace Q484.End48

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod 2) V] [Module (ZMod 2) W]

theorem firstCoordinate_ker_stable (p : V →ₗ[ZMod 2] W)
    (T : V → V) (σ : W →ₗ[ZMod 2] W)
    (equivariant : ∀ x, p (T x) = σ (p x)) :
    Set.MapsTo T (LinearMap.ker p) (LinearMap.ker p) := by
  intro x hx
  change p x = 0 at hx
  change p (T x) = 0
  rw [equivariant, hx, map_zero]

theorem firstCoordinate_ne_zero (p : V →ₗ[ZMod 2] W) (x y : V)
    (independent : LinearIndependent (ZMod 2) ![p x, p y]) :
    p ≠ 0 := by
  intro hp
  have hx : p x ≠ 0 := independent.ne_zero (0 : Fin 2)
  exact hx (by simp [hp])

end Q484.End48
