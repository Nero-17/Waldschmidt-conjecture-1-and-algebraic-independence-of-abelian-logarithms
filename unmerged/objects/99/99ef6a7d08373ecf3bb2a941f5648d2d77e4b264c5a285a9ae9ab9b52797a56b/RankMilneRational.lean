import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Algebra.Ring.Subring.Basic

namespace Q484.HeightFull

variable {H G : Type*} [AddCommGroup H] [AddCommGroup G]

theorem rankMilneRational (R : Subring ℂ) (act : R →+* AddMonoid.End G)
    (e : H ≃+ G) (f : AddMonoid.End H)
    (lift : ∃ z : R, ∀ y, e (f y) = act z (e y))
    (hR : ∀ z ∈ R, ∃ a : ℤ, z = (a : ℂ)) :
    ∃ n : ℤ, ∀ y, f y = n • y := by
  obtain ⟨z,hz⟩ := lift
  obtain ⟨a,ha⟩ := hR _ z.property
  have eq : z = (a : R) := Subtype.ext ha
  refine ⟨a,fun y => e.injective ?_⟩
  rw [hz,eq,map_intCast,AddMonoid.End.intCast_apply,map_zsmul]

theorem rankMilneQuadratic (R : Subring ℂ) (act : R →+* AddMonoid.End G)
    (e : H ≃+ G) (f : AddMonoid.End H)
    (lift : ∃ z : R, ∀ y, e (f y) = act z (e y))
    (ω : R) (hR : ∀ z ∈ R, ∃ a c : ℤ, z = (a : ℂ) + c * (ω : ℂ)) :
    ∃ a c : ℤ, ∀ y, e (f y) = a • e y + c • act ω (e y) := by
  obtain ⟨z,hz⟩ := lift
  obtain ⟨a,c,h⟩ := hR _ z.property
  have eq : z = (a : R) + c * ω := Subtype.ext h
  refine ⟨a,c,fun y => ?_⟩
  rw [hz,eq,map_add,map_mul,map_intCast,map_intCast]
  rfl

#print axioms rankMilneRational
#print axioms rankMilneQuadratic
end Q484.HeightFull
