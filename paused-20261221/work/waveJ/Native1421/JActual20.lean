import Mathlib
namespace Q484.Native1421
theorem fineKernelInjective {R V W L : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    [AddCommGroup L] [Module R L]
    (φ : V →ₗ[R] W) (B : V →ₗ[R] V →ₗ[R] L)
    (h : ∀ x : LinearMap.ker φ, (∀ y : LinearMap.ker φ, B x.val y.val = 0) → x = 0) :
    Function.Injective (fun x : LinearMap.ker φ => fun y : LinearMap.ker φ => B x.val y.val) := by
  intro x y hxy
  apply sub_eq_zero.mp
  apply h
  intro z
  have hz : B x.val z.val = B y.val z.val := congrFun hxy z
  change B (x.val - y.val) z.val = 0
  rw [map_sub, LinearMap.sub_apply, hz, sub_self]
end Q484.Native1421
