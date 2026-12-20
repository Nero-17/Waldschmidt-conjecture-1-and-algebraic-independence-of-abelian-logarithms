import Q484.CrystalFull.JetModelJinWard
import Q484.CrystalFull.JetModelSecant
namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve WeierstrassCurve.Affine Polynomial
set_option maxHeartbeats 1400000
variable {k : Type} [Field k] [DecidableEq k] (D : WeierstrassCurve k)

theorem jetModelJinSec (x y : k) (h : D.toAffine.Nonsingular x y)
    (Q : D.toAffine.Point) (nq : Q ≠ 0) (ne : affineCoords D.toAffine Q false ≠ x) :
    let P : D.toAffine.Point := Point.some x y h
    let d := 2*y+D.a₁*x+D.a₃
    let v := 3*x^2+2*D.a₂*x+D.a₄-D.a₁*y
    (x-affineCoords D.toAffine Q false)*(x-affineCoords D.toAffine (Q+P) false) =
      v-d*jetSec D.toAffine Q P := by
  let P : D.toAffine.Point := Point.some x y h
  have a := jetSec_eqn D.toAffine Q P nq (by simp [P]) ne
  have b := (jetSec_add D.toAffine Q P nq (by simp [P]) ne).1
  change affineCoords D.toAffine (Q+P) false =
    jetSec D.toAffine Q P ^2 + D.a₁*jetSec D.toAffine Q P-D.a₂-affineCoords D.toAffine Q false-x at b
  change (2*y+D.a₁*x+D.a₃)*jetSec D.toAffine Q P + (affineCoords D.toAffine Q false-x)*
      jetSec D.toAffine Q P*(jetSec D.toAffine Q P+D.a₁)+D.a₁*y =
      (affineCoords D.toAffine Q false)^2+affineCoords D.toAffine Q false*x+x^2+
      D.a₂*(affineCoords D.toAffine Q false+x)+D.a₄ at a
  dsimp only
  rw [b]
  linear_combination a

private theorem prodSec (x u d v a c b r s t : k)
    (hp : (x-u)*s = v-d*r) (hm : (x-u)*t = v-d*b)
    (hs : (x-u)*(r+b+a) = d) (hx : s = 2*x+u+c-r^2-a*r+(0:k)) :
    (x-u)^2*s*t = d^2*(x-u)-((3*x+c)*d^2-a*v*d-v^2) := by
  linear_combination ((x-u)*t+d*(r+a+b))*hp + (v-d*r)*hm +
    (-d*s)*hs - d^2*hx

theorem jetModelJinProduct (x y : k) (h : D.toAffine.Nonsingular x y)
    (Q : D.toAffine.Point) (nq : Q ≠ 0) (ne : affineCoords D.toAffine Q false ≠ x) :
    let P : D.toAffine.Point := Point.some x y h
    (x-affineCoords D.toAffine Q false)^2*(x-affineCoords D.toAffine (Q+P) false)*
      (x-affineCoords D.toAffine (Q-P) false) =
      (2*y+D.a₁*x+D.a₃)^2*(x-affineCoords D.toAffine Q false)-D.Ψ₃.eval x := by
  let P : D.toAffine.Point := Point.some x y h
  have nx : ∀ A : D.toAffine.Point, affineCoords D.toAffine (-A) false =
      affineCoords D.toAffine A false := by intro A; cases A <;> rfl
  have ny : affineCoords D.toAffine (-Q) true = -affineCoords D.toAffine Q true -
    D.a₁*affineCoords D.toAffine Q false-D.a₃ := by
    cases Q with
    | zero => exact (nq rfl).elim
    | some u v g => rfl
  have m := jetModelJinSec D x y h (-Q) (neg_ne_zero.mpr nq) (by rwa [nx])
  dsimp only at m ⊢
  rw [nx,show -Q+Point.some x y h = -(Q-P) by dsimp [P]; abel,nx] at m
  rw [jetModelThirdIdentity D x y h]
  refine prodSec _ _ _ _ _ _ _ _ _ _ (jetModelJinSec D x y h Q nq ne) m ?_ ?_
  · rw [jetSec,jetSec,nx,ny]
    change (x-affineCoords D.toAffine Q false)*((affineCoords D.toAffine Q true-y)/
      (affineCoords D.toAffine Q false-x)+(-affineCoords D.toAffine Q true-
      D.a₁*affineCoords D.toAffine Q false-D.a₃-y)/(affineCoords D.toAffine Q false-x)+D.a₁) = _
    have e := sub_ne_zero.mpr ne
    field_simp
    ring
  · rw [(jetSec_add D.toAffine Q P nq (by simp [P]) ne).1]
    change x-(_+D.a₁*jetSec D.toAffine Q P-D.a₂-affineCoords D.toAffine Q false-x) = _
    ring
end Q484.CrystalFull
