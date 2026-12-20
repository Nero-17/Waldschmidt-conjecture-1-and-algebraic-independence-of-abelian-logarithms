import Mathlib

namespace Q484.HeightFull

theorem rankMilneAction {G : Type*} [AddCommGroup G] {R : Subring ℂ}
    (act : R →+* AddMonoid.End G) (conjugation : AddMonoid.End G)
    (compat : ∀ a b : R, (b : ℂ) = star (a : ℂ) →
      ∀ y, conjugation (act a y) = act b (conjugation y))
    (ω : R) (t d : ℤ)
    (poly : (ω : ℂ) * ω = (t : ℂ) * ω - d)
    (trace : star (ω : ℂ) = (t : ℂ) - ω) :
    (∀ y, act ω (act ω y) = t • act ω y - d • y) ∧
    (∀ y, conjugation (act ω y) = t • conjugation y - act ω (conjugation y)) := by
  have eq : ω * ω = (t : R) * ω - (d : R) := by
    apply Subtype.ext
    simpa using poly
  have tr : (((t : R) - ω : R) : ℂ) = star (ω : ℂ) := by
    simpa using trace.symm
  constructor
  · have h := congrArg act eq
    rw [map_mul, map_sub, map_mul, map_intCast, map_intCast] at h
    intro y
    have hy := DFunLike.congr_fun h y
    change act ω (act ω y) = (t : AddMonoid.End G) (act ω y) - (d : AddMonoid.End G) y at hy
    simpa only [AddMonoid.End.intCast_apply] using hy
  · intro y
    rw [compat ω _ tr y, map_sub, map_intCast]
    change (t : AddMonoid.End G) (conjugation y) - act ω (conjugation y) = _
    rw [AddMonoid.End.intCast_apply]

end Q484.HeightFull
#print axioms Q484.HeightFull.rankMilneAction
