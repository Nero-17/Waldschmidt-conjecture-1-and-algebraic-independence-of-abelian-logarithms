import Q484.Crystal.RealVeluSpecFour23

namespace Q484.Crystal.NeroFirstCopy

/-- Changing the marking transports the endomorphism and all four tests together. -/
theorem firstDeuringRealVeluChangeMark23 {G D Y U : Type*}
    [AddCommGroup G] [AddCommGroup D] [AddCommGroup Y] [AddCommGroup U]
    (r : G →+ D) (f : D ≃+ Y) (src : D ≃+ U)
    (lift : G →+ G) (a : Y →+ Y) (β : Fin 4 → U →+ U)
    (commutes : ∀ x, f (r (lift x)) = a (f (r x))) :
    let e := f.symm.trans src
    let action := e.toAddMonoidHom.comp (a.comp e.symm.toAddMonoidHom)
    (∀ x, src (r (lift x)) = action (src (r x))) ∧
    (∀ j x, β j (src (r x)) = 0 ↔
      (e.symm.toAddMonoidHom.comp ((β j).comp e.toAddMonoidHom)) (f (r x)) = 0) := by
  intro e action
  have eq (d : D) : e (f d) = src d := congrArg src (f.symm_apply_apply d)
  constructor
  · intro x
    change src (r (lift x)) = e (a (e.symm (src (r x))))
    rw [← eq, ← eq (r x), e.symm_apply_apply, commutes]
  · intro j x
    change β j (src (r x)) = 0 ↔ e.symm (β j (e (f (r x)))) = 0
    rw [eq]
    exact ⟨fun h => by rw [h, map_zero],
      fun h => e.symm.injective (h.trans (map_zero e.symm).symm)⟩

#print axioms firstDeuringRealVeluChangeMark23
end Q484.Crystal.NeroFirstCopy
