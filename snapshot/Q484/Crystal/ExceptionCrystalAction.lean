import Q484.JointCrystal.Entry75Action

namespace Q484.Crystal
open Module Q484.JointCrystal
variable {K C M N ι : Type} [Field K] [CharZero K]
  [AddCommGroup C] [Module K C] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N]

/-- The two crystalline-to-de Rham comparisons transport every pullback
on the common fibre. Cup normalization fixes the determinant. -/
theorem exceptionCrystalAction (r : Basis (Fin 2) K M) (s : Basis (Fin 2) K N)
    (a : C ≃ₗ[K] M) (b : C ≃ₗ[K] N) (u : ι → C →ₗ[K] C)
    (cup : N →ₗ[K] N →ₗ[K] K) (alt : ∀ x, cup x x = 0)
    (target : cup (s 0) (s 1) = 1)
    (ref : cup (b (a.symm (r 0))) (b (a.symm (r 1))) = 1) :
    let X := LinearMap.toMatrix r s (a.symm.trans b).toLinearMap
    X.det = 1 ∧ ∀ d,
      X * LinearMap.toMatrix r r (a.toLinearMap.comp ((u d).comp a.symm.toLinearMap)) =
      LinearMap.toMatrix s s (b.toLinearMap.comp ((u d).comp b.symm.toLinearMap)) * X := by
  let e := a.symm.trans b
  have norm : CurveAction r s e 0 0 (0 : Matrix (Fin 2) (Fin 2) K) :=
    { crystal := C
      reference := a.symm
      target := b.symm
      injective := b.symm.injective
      action := fun _ => 0
      compare := fun x => b.symm_apply_apply (a.symm x)
      ref_action := fun _ => map_zero a.symm
      target_action := fun _ => map_zero b.symm
      columns := by intro j; simp
      cup := cup
      alt := alt
      norm_target := target
      norm_ref := ref }
  intro X
  refine ⟨norm.realize.2.2, fun d => ?_⟩
  unfold X
  rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
  apply congrArg (LinearMap.toMatrix r s)
  apply LinearMap.ext
  intro x
  change b (a.symm (a (u d (a.symm x)))) = b (u d (b.symm (b (a.symm x))))
  rw [a.symm_apply_apply, b.symm_apply_apply]

#print axioms exceptionCrystalAction
end Q484.Crystal
