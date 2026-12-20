import Q484.JointCrystal.Entry75RationalMultiplier

namespace Q484.Crystal.NeroFirstCopy
open Q484.JointCrystal Q484.CrystalFull
open scoped PeriodPair

theorem firstPeriodCMRoot {H : Type} [AddCommGroup H] (e : ℂ →+ H)
    (surj : Function.Surjective e) (u : ℂ) (hu : u^2 + u + 1 = 0)
    (f : AddMonoid.End H) (cube : ∀ x, f (f (f x)) = x)
    (nontriv : ∃ x, f x ≠ x)
    (lift : ∃ t : ℂ, ∀ z, e (t*z) = f (e z)) :
    ∃ g : AddMonoid.End H, ∀ z, e (u*z) = g (e z) := by
  obtain ⟨t,ht⟩ := lift
  obtain ⟨x,hx⟩ := nontriv
  obtain ⟨z,rfl⟩ := surj x
  have hn : t ≠ 1 := by
    intro h
    exact hx ((ht z).symm.trans (by rw [h,one_mul]))
  have hc : t^3 - 1 = 0 := by
    by_contra h
    have ker (v : ℂ) : e ((t^3 - 1)*v) = 0 := by
      rw [show (t^3 - 1)*v = t*(t*(t*v)) - v by ring, map_sub, ht, ht, ht, cube, sub_self]
    have hz := ker (z / (t^3 - 1))
    rw [mul_div_cancel₀ _ h] at hz
    exact hx (by rw [hz,map_zero])
  have quad : t^2 + t + 1 = 0 := by
    apply (mul_eq_zero.mp (show (t-1)*(t^2+t+1) = 0 by linear_combination hc)).resolve_left
    exact sub_ne_zero.mpr hn
  have alt : (u-t)*(u-t^2) = 0 := by
    linear_combination hu - u * quad + hc
  rcases mul_eq_zero.mp alt with h | h
  · exact ⟨f,by rw [sub_eq_zero.mp h]; exact ht⟩
  · refine ⟨f.comp f,fun v => ?_⟩
    rw [sub_eq_zero.mp h,pow_two,mul_assoc,ht,ht]
    rfl

theorem firstPeriodCMRational (W : WeierstrassCurve ℂ) [W.IsElliptic]
    (exp : ℂ →+ W.toAffine.Point) (L : PeriodPair) (surj : Function.Surjective exp)
    (ker : ∀ z, exp z = 0 ↔ z ∈ L.lattice)
    (param : ∀ v ∉ L.lattice,
      let x := ℘[L] v - W.b₂ / 12
      let y := (℘'[L] v - W.a₁*x - W.a₃) / 2
      ∃ hn : W.toAffine.Nonsingular x y, exp v = .some x y hn)
    (u : ℂ) (hu : u^2 + u + 1 = 0)
    (fc : AddMonoid.End W.toAffine.Point) (rat : ∃ T, represents W T fc)
    (cube : ∀ x, fc (fc (fc x)) = x) (nontriv : ∃ x, fc x ≠ x) :
    ∃ g : AddMonoid.End W.toAffine.Point, ∀ z, exp (u*z) = g (exp z) :=
  firstPeriodCMRoot exp surj u hu fc cube nontriv
    (entry75RationalMultiplier W exp L surj ker param fc rat)

#print axioms firstPeriodCMRational
end Q484.Crystal.NeroFirstCopy
