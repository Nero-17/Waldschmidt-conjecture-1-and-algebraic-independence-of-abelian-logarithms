import Mathlib
namespace Q484.Height
open WeierstrassCurve.Affine
set_option maxHeartbeats 2200000
theorem longBallAffine {K : Type*} [Field K] [DecidableEq K]
    (E : WeierstrassCurve K) (x y u v l c : K)
    (h : E.toAffine.Nonsingular x y) (hy : y ≠ 0) (hv : v ≠ 0)
    (same : x=u → y=v) (hne : ¬(x=u ∧ y=E.toAffine.negY u v))
    (p : 1/y=l*(x/y)+c) (q : 1/v=l*(u/v)+c)
    (tangent : x=u →
      l*(1-E.a₂*(x/y)^2-E.a₄*(x/y)*(1/y+1/y)-E.a₆*((1/y)^2+1/y*(1/y)+(1/y)^2)
        +E.a₁*(x/y)+E.a₃*(1/y+1/y)) =
      (x/y)^2+(x/y)*(x/y)+(x/y)^2+E.a₂*(x/y+x/y)*(1/y)+E.a₄*(1/y)^2-E.a₁*(1/y)) :
    c ≠ 0 ∧ c*E.toAffine.slope x u y v = -l := by
  have pc : c*y = 1-l*x := by field_simp at p; linear_combination -p
  have qc : c*v = 1-l*u := by field_simp at q; linear_combination -q
  have hs : c*E.toAffine.slope x u y v = -l := by
    by_cases hx : x=u
    · have ne : y ≠ E.toAffine.negY u v := fun e => hne ⟨hx,e⟩
      rw [slope_of_Y_ne hx ne,← mul_div_assoc]
      have ne' : y ≠ E.toAffine.negY x y := by simpa only [← hx,← same hx] using ne 
      apply (div_eq_iff (sub_ne_zero.mpr ne')).mpr
      have ht := tangent hx
      field_simp at ht
      have he := (equation_iff _ _).mp h.1
      unfold negY
      apply mul_right_cancel₀ hy
      linear_combination (3*x^2+2*E.a₂*x+E.a₄-E.a₁*y)*pc - ht + 3*l*he
    · rw [slope_of_X_ne hx,← mul_div_assoc]
      apply (div_eq_iff (sub_ne_zero.mpr hx)).mpr
      rw [mul_sub,pc,qc]
      ring
  refine ⟨?_,hs⟩
  intro hc
  rw [hc,zero_mul] at hs pc
  have hl : l = 0 := neg_eq_zero.mp hs.symm
  simp [hl] at pc
#print axioms longBallAffine
end Q484.Height

