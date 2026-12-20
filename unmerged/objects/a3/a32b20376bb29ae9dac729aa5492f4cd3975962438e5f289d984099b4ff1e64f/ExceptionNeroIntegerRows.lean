import Q484.Stopping.Space
import Q484.Crystal.ExceptionNeroPreimage

namespace Q484.Crystal
open Q484.Stopping

variable {E I J : Type} [Field E] [Algebra E ℂ]

theorem exceptionNeroIntegerRowsComap [Fintype J]
    (ι : (I → E) →ₗ[E] (I → ℂ)) (F : Set (J → ℤ))
    (R : (I → ℂ) →ₗ[ℂ] (J → ℂ)) (r : (I → E) →ₗ[E] (J → E))
    (hr : ∀ v j, R (ι v) j = algebraMap E ℂ (r v j)) :
    exceptionNeroReadoutRows ι ((equationSpace ℂ F).comap R) := by
  refine ⟨F, fun f => (integralForm ℂ f.val).comp R,
    fun f => (integralForm E f.val).comp r, ?_, ?_⟩
  · intro u
    simp only [Submodule.mem_comap, equationSpace_iff, LinearMap.comp_apply, Subtype.forall]
  · intro f v
    simp only [LinearMap.comp_apply, integralForm_apply, hr, map_sum, map_mul, map_intCast]

theorem exceptionNeroIntegerRows [Fintype I]
    (ι : (I → E) →ₗ[E] (I → ℂ)) (hi : ∀ v i, ι v i = algebraMap E ℂ (v i))
    (F : Set (I → ℤ)) : exceptionNeroReadoutRows ι (equationSpace ℂ F) := by
  simpa only [Submodule.comap_id] using
    (exceptionNeroIntegerRowsComap ι F LinearMap.id LinearMap.id hi)

#print axioms exceptionNeroIntegerRowsComap
#print axioms exceptionNeroIntegerRows
end Q484.Crystal
