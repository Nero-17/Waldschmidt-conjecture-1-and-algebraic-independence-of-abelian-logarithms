import Q484.HeightFull.LongTorsionPoint
namespace Q484.JointCrystal
open WeierstrassCurve.Affine
set_option maxHeartbeats 1800000
theorem many_real_cost_secant {L : Type} [Field L] [DecidableEq L]
    (E : WeierstrassCurve.Affine L) (x y u v : L)
    (h : E.Nonsingular x y) (k : E.Nonsingular u v)
    (hn : ¬ (x = u ∧ y = E.negY u v)) :
    let s := E.slope x u y v
    s * (x-u) = y-v ∧
      s * (y+v+E.a₁*x+E.a₃) = x^2+x*u+u^2+E.a₂*(x+u)+E.a₄-E.a₁*v := by
  intro s
  by_cases hx : x = u
  · have hy : y = v := by
      rcases (Point.X_eq_iff (h₁ := h) (h₂ := k)).mp hx with e | e
      · exact (Point.some.inj e).2
      rw [Point.neg_some] at e
      exact (hn (Point.some.inj e)).elim
    subst u v
    have ne : y ≠ E.negY x y := fun e => hn ⟨rfl,e⟩
    refine ⟨by simp,?_⟩
    have hs := (div_eq_iff (sub_ne_zero.mpr ne)).mp (slope_of_Y_ne (W := E) rfl ne).symm
    unfold s
    unfold negY at hs
    linear_combination -hs
  · have hs : s*(x-u) = y-v := by
      unfold s
      rw [slope_of_X_ne hx,div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
    refine ⟨hs,?_⟩
    apply mul_left_cancel₀ (sub_ne_zero.mpr hx)
    linear_combination (y+v+E.a₁*x+E.a₃)*hs + (equation_iff _ _).mp h.1 - (equation_iff _ _).mp k.1
#check IsIntegrallyClosed.isIntegral_iff
#check IsIntegrallyClosed.algebraMap_eq_of_integral
#check Polynomial.monic_X_pow_add
#check Polynomial.monic_X_pow_add_C_mul_X_add_C
#check WeierstrassCurve.Affine.nonsingular_iff
#check WeierstrassCurve.Affine.nonsingular_iff_equation
#check WeierstrassCurve.Affine.equation_iff
#print WeierstrassCurve.Affine.addX
end Q484.JointCrystal

