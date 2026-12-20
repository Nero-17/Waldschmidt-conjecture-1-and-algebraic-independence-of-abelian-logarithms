import Q484.CrystalFull.TransportAvoidKernelGluePoint
import Q484.CrystalFull.TransportAtOriginResult
namespace Q484.Crystal
open WeierstrassCurve.Affine
set_option maxHeartbeats 1500000
theorem TransportAt.origin_zero {O M k : Type*} [CommRing O] [Field M] [Field k] [Algebra O M]
    {R : Subalgebra O M} {v : R →+* k}
    {W : WeierstrassCurve M} {D : WeierstrassCurve k}
    {x y c : M} {i j : k} (hc : TransportAt v c j)
    (h₁ : TransportAt v W.a₁ D.a₁) (h₂ : TransportAt v W.a₂ D.a₂)
    (h₃ : TransportAt v W.a₃ D.a₃) (h₄ : TransportAt v W.a₄ D.a₄)
    (h₆ : TransportAt v W.a₆ D.a₆)
    (hx : TransportAt v (x/(y-c)) i) (hy : TransportAt v (y-c)⁻¹ 0)
    (he : W.toAffine.Equation x y) : TransportAt v (x/(y-c)) 0 := by
  by_cases hn : y-c = 0
  · rw [hn,div_zero]
    simpa using TransportAt.of_mem v 0
  let z := (y-c)⁻¹
  rw [div_eq_mul_inv] at hx ⊢
  have one : TransportAt v (1 : M) 1 := by simpa using TransportAt.of_mem v 1
  have yy : TransportAt v (y*z) 1 := by
    rw [show y*z = 1 + c*z by dsimp [z]; linear_combination mul_inv_cancel₀ hn]
    simpa using one.add (hc.mul hy)
  rw [WeierstrassCurve.Affine.equation_iff] at he
  have h : TransportAt v ((x*z)^3) 0 := by
    rw [show (x*z)^3 = ((y*z)^2 + W.a₁*(x*z)*(y*z) + W.a₃*(y*z)*z -
        W.a₂*(x*z)^2 - W.a₄*(x*z)*z - W.a₆*z^2)*z by linear_combination -z^3 * he]
    simpa only [mul_zero] using (((((((yy.pow 2).add ((h₁.mul hx).mul yy)).add
      ((h₃.mul yy).mul hy)).sub (h₂.mul (hx.pow 2))).sub ((h₄.mul hx).mul hy)).sub
      (h₆.mul (hy.pow 2))).mul hy)
  have hi : i = 0 := eq_zero_of_pow_eq_zero ((hx.pow 3).unique h)
  rwa [hi] at hx
#print axioms TransportAt.origin_zero
end Q484.Crystal
