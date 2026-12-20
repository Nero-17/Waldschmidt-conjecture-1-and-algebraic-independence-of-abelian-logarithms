import Q484.CrystalFull.TransportAvoidKernelChord
namespace Q484.Crystal.TransportAt
variable {O M k : Type*} [CommRing O] [Field M] [Field k] [Algebra O M]
    {R : Subalgebra O M} {v : R →+* k}
    {W : WeierstrassCurve M} {E : WeierstrassCurve k}
    {x y u w r s : M} {i j : k}

theorem origin {c : M} {l : k} (hc : TransportAt v c l)
    (h₁ : TransportAt v W.a₁ E.a₁) (h₂ : TransportAt v W.a₂ E.a₂)
    (h₃ : TransportAt v W.a₃ E.a₃) (h₄ : TransportAt v W.a₄ E.a₄)
    (h₆ : TransportAt v W.a₆ E.a₆)
    (hx : TransportAt v (x/(y-c)) 0) (hy : TransportAt v (y-c)⁻¹ 0)
    (hu : TransportAt v u i) (hw : TransportAt v w j)
    (he : W.toAffine.Equation x y) (hn : y-c ≠ 0) (h : chordEquations W x y u w r s) :
    TransportAt v r i ∧ TransportAt v s j := by
  let z := (y-c)⁻¹
  rw [div_eq_mul_inv] at hx
  have one : TransportAt v (1 : M) 1 := by simpa using of_mem v 1
  have yy : TransportAt v (y*z) 1 := by
    rw [show y*z = 1 + c*z by dsimp [z]; linear_combination mul_inv_cancel₀ hn]
    simpa using one.add (hc.mul hy)
  have dx : TransportAt v ((x-u)*z) 0 := by
    rw [sub_mul]
    simpa using hx.sub (hu.mul hy)
  rw [WeierstrassCurve.Affine.equation_iff] at he
  have d : TransportAt v ((x-u)^3*z^2) 1 := by
    rw [show (x-u)^3*z^2 =
      (y*z)^2 + W.a₁*(x*z)*(y*z) + W.a₃*(y*z)*z -
      W.a₂*(x*z)^2 - W.a₄*(x*z)*z - W.a₆*z^2 -
      u*((x*z)^2+(x*z)*((x-u)*z)+((x-u)*z)^2) by linear_combination -z^2 * he]
    simpa only [z, mul_zero, zero_mul, zero_add, add_zero, zero_sub, sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), one_pow, mul_one] using (((((((yy.pow 2).add ((h₁.mul hx).mul yy)).add ((h₃.mul yy).mul hy)).sub
      (h₂.mul (hx.pow 2))).sub ((h₄.mul hx).mul hy)).sub (h₆.mul (hy.pow 2))).sub
      (hu.mul (((hx.pow 2).add (hx.mul dx)).add (dx.pow 2))))
  have f : TransportAt v ((r-u)*(x-u)^2*z) (-(j+j+E.a₃+E.a₁*i)) := by
    rw [show (r-u)*(x-u)^2*z =
      (W.a₄+(W.a₂+W.a₂)*u+(u^2+u^2+u^2)-W.a₁*w)*(x*z) -
      (w+w+W.a₃+W.a₁*u)*(y*z) +
      (W.a₆+w^2+W.a₁*u*w-(W.a₂+u+u)*u^2)*z by
        linear_combination z * h.1 + z * he]
    simpa only [z, mul_zero, zero_mul, zero_add, add_zero, zero_sub, sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), one_pow, mul_one] using ((((((h₄.add ((h₂.add h₂).mul hu)).add
      (((hu.pow 2).add (hu.pow 2)).add (hu.pow 2))).sub (h₁.mul hw)).mul hx).sub
      ((((hw.add hw).add h₃).add (h₁.mul hu)).mul yy)).add
      ((((h₆.add (hw.pow 2)).add ((h₁.mul hu).mul hw)).sub
        (((h₂.add hu).add hu).mul (hu.pow 2))).mul hy))
  have hr : TransportAt v r i := by
    apply cancel _ d one_ne_zero
    rw [show r*((x-u)^3*z^2) = (r-u)*(x-u)^2*z*((x-u)*z)+u*((x-u)^3*z^2) by ring]
    simpa using (f.mul dx).add (hu.mul d)
  refine ⟨hr,?_⟩
  apply cancel _ d one_ne_zero
  rw [show s*((x-u)^3*z^2) = -((y*z-w*z)*((r-u)*(x-u)^2*z)) -
      (w+W.a₁*r+W.a₃)*((x-u)^3*z^2) by linear_combination (x-u)^2*z^2 * h.2]
  have H := (((yy.sub (hw.mul hy)).mul f).neg).sub (((hw.add (h₁.mul hr)).add h₃).mul d)
  convert H using 1
  ring
#print axioms origin
end Q484.Crystal.TransportAt

