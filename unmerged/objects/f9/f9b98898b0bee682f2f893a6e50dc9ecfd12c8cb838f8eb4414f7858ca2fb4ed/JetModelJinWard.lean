import Q484.CrystalFull.JetModelJinOfPre
namespace Q484.CrystalFull
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
set_option maxHeartbeats 1800000
variable {k : Type} [Field k] [DecidableEq k] (D : WeierstrassCurve k)

noncomputable def jetModelWard (x y : k) : ℤ → k :=
  normEDS (2*y+D.a₁*x+D.a₃) (D.Ψ₃.eval x) (D.preΨ₄.eval x)

theorem jetModelWardPre (x y : k) (h : D.toAffine.Nonsingular x y) (n : ℤ) :
    jetModelWard D x y n = (D.preΨ n).eval x * if Even n then 2*y+D.a₁*x+D.a₃ else 1 := by
  have e := map_preNormEDS (evalRingHom x) (D.Ψ₂Sq ^ 2) D.Ψ₃ D.preΨ₄ n
  simp only [coe_evalRingHom,eval_pow,← jetModelTwoSquare D x y h.1,← pow_mul] at e
  rw [jetModelWard,normEDS,preΨ,e]

theorem jetModelWardRec (x y : k) (m n : ℤ) :
    let w := jetModelWard D x y
    w (m+n)*w (m-n) = w (m+1)*w (m-1)*w n^2 - w (n+1)*w (n-1)*w m^2 := by
  have e := IsEllipticSequence.normEDS (2*y+D.a₁*x+D.a₃) (D.Ψ₃.eval x) (D.preΨ₄.eval x) m n 1
  simp only [IsEllipticNet.rel,add_zero,normEDS_one,mul_one] at e
  dsimp only [jetModelWard]
  linear_combination e

theorem jetModelFourthIdentity (x y : k) (h : D.toAffine.Nonsingular x y) :
    let d := 2*y+D.a₁*x+D.a₃
    let v := 3*x^2+2*D.a₂*x+D.a₄-D.a₁*y
    D.preΨ₄.eval x = (2*v+D.a₁*d)*D.Ψ₃.eval x-d^4 := by
  dsimp only
  rw [show 2*(3*x^2+2*D.a₂*x+D.a₄-D.a₁*y)+D.a₁*(2*y+D.a₁*x+D.a₃) =
    6*x^2+D.b₂*x+D.b₄ by unfold b₂ b₄; ring,show (2*y+D.a₁*x+D.a₃)^4 =
    (D.Ψ₂Sq.eval x)^2 by rw [← jetModelTwoSquare D x y h.1]; ring]
  simp only [preΨ₄,Ψ₃,Ψ₂Sq,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X,eval_ofNat]
  unfold b₂ b₄ b₆ b₈
  ring
end Q484.CrystalFull
