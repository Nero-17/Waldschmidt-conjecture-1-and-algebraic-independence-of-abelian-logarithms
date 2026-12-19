import Q484.Crystal.ExceptionNeroFirstIntegralPlaces
namespace Q484.Crystal.NeroFirstCopy
open Module MulOpposite TensorProduct
open scoped Classical
set_option backward.isDefEq.respectTransparency true
variable {K D H W : Type} [Field K] [Ring D] [AddCommGroup H] [Module K H]
    [AddCommGroup W] [Module K W]

noncomputable def firstRedEnd (p : Dᵐᵒᵖ →+* Module.End K H) (red : H ≃ₗ[K] W) :
    Dᵐᵒᵖ →+* Module.End K W where
  toFun d := red.toLinearMap.comp ((p d).comp red.symm.toLinearMap)
  map_zero' := by simp
  map_one' := by ext z; simp
  map_add' := by intro a b; simp only [map_add,LinearMap.add_comp,LinearMap.comp_add]
  map_mul' := by intro a b; ext z; simp [Module.End.mul_apply]

theorem firstRedEnd_comm (p : Dᵐᵒᵖ →+* Module.End K H) (red : H ≃ₗ[K] W) (d : D) (z : H) :
    firstRedEnd p red (op d) (red z) = red (p (op d) z) := by
  change red (p (op d) (red.symm (red z))) = _
  rw [red.symm_apply_apply]

theorem firstRedEnd_integral (p : Dᵐᵒᵖ →+* Module.End K H) (red : H ≃ₗ[K] W) (d : D)
    (s : Module.End K W) (comm : ∀ z, s (red z) = red (p (op d) z)) :
    s = firstRedEnd p red (op d) := by
  ext z
  obtain ⟨y,rfl⟩ := red.surjective z
  rw [comm,firstRedEnd_comm]

#print axioms firstRedEnd_integral
end Q484.Crystal.NeroFirstCopy
