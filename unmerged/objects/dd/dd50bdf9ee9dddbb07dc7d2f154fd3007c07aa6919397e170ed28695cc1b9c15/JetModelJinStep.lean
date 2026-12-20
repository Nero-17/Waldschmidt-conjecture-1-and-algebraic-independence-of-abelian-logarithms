import Q484.CrystalFull.JetModelJinPeriod
namespace Q484.CrystalFull
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
variable {k : Type} [Field k] [DecidableEq k] (D : WeierstrassCurve k)

theorem jetModelWardStep (d c r s t a b u v w : k) (na : a ≠ 0) (nb : b ≠ 0)
    (hr : r*b^2 = a*u) (hs : s*u^2 = b*v)
    (prod : s^2*t*r = d^2*s-c) (ward : w*a = v*b*d^2-c*u^2) :
    t*v^2 = u*w := by
  apply mul_right_cancel₀ (mul_ne_zero na (pow_ne_zero 2 nb))
  calc
    _ = t*(b*v)^2*a := by ring
    _ = s^2*t*(a*u)*u^3 := by rw [← hs]; ring
    _ = (s^2*t*r)*b^2*u^3 := by rw [← hr]; ring
    _ = u*b^2*((s*u^2)*d^2-c*u^2) := by rw [prod]; ring
    _ = u*b^2*(w*a) := by rw [hs,ward]; ring
    _ = _ := by ring

theorem jetModelWardShift (x y : k) (m : ℕ) :
    let w : ℕ → k := fun i => jetModelWard D x y i
    w (m+4)*w m = w (m+3)*w (m+1)*(2*y+D.a₁*x+D.a₃)^2-D.Ψ₃.eval x*w (m+2)^2 := by
  have e := jetModelWardRec D x y ((m:ℤ)+2) 2
  dsimp only at e ⊢
  rw [show (m:ℤ)+2+2 = m+4 by ring,show (m:ℤ)+2-2 = m by ring,
    show (m:ℤ)+2+1 = m+3 by ring,show (m:ℤ)+2-1 = m+1 by ring,
    show (2:ℤ)+1 = 3 by decide,show (2:ℤ)-1 = 1 by decide] at e
  simpa only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,jetModelWard,normEDS_one,
    normEDS_two,normEDS_three,mul_one] using e
end Q484.CrystalFull
