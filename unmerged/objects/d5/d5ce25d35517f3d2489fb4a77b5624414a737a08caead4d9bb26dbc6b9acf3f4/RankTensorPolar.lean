import Q484.Height.BernardiUniqueGlobal

namespace Q484.Height
open scoped TensorProduct

theorem rankTensorPolar {G F : Type} [AddCommGroup G] [Field F] [CharZero F]
    {b h : G → F} (hh : BernardiNormalized b h) (q : G →+ F) :
    ∃ (B : LinearMap.BilinForm F (F ⊗[ℤ] G)) (f : (F ⊗[ℤ] G) →ₗ[F] F),
      (∀ x y : G, B (1 ⊗ₜ[ℤ] x) (1 ⊗ₜ[ℤ] y) = heightPolar h x y) ∧
      (∀ x : G, f (1 ⊗ₜ[ℤ] x) = q x) := by
  let η (x : G) : G →+ F :=
    { toFun := heightPolar h x
      map_zero' := by
        have e := hh.polar.2.2.1 x 0 0
        rw [add_zero] at e
        exact (add_left_cancel (show heightPolar h x 0 + heightPolar h x 0 =
          heightPolar h x 0 + 0 by rw [← e,add_zero]))
      map_add' := hh.polar.2.2.1 x }
  let u : G →+ (G →ₗ[ℤ] F) :=
    { toFun := fun x => (η x).toIntLinearMap
      map_zero' := by
        apply LinearMap.ext
        intro y
        change heightPolar h 0 y = 0
        rw [hh.polar.1]
        exact (η y).map_zero
      map_add' := by
        intro x y
        apply LinearMap.ext
        exact hh.polar.2.1 x y }
  let v : G →+ ((F ⊗[ℤ] G) →ₗ[F] F) :=
    (LinearMap.liftBaseChangeEquiv F).toAddEquiv.toAddMonoidHom.comp u
  refine ⟨LinearMap.liftBaseChangeEquiv F v.toIntLinearMap,
    LinearMap.liftBaseChangeEquiv F q.toIntLinearMap,?_,?_⟩
  · intro x y
    change ((1 : F) • v x) (1 ⊗ₜ[ℤ] y) = _
    rw [one_smul]
    change (1 : F) • heightPolar h x y = _
    exact one_smul _ _
  · intro x
    change (1 : F) • q x = _
    exact one_smul _ _

#print axioms rankTensorPolar
end Q484.Height
