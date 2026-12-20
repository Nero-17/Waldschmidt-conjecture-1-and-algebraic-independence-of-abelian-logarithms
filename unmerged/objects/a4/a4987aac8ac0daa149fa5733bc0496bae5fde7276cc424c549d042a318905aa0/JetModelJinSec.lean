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
  linear_combination ((x-u)*t-d*(r+a))*hp + (v-d*r)*hm +
    (-d*s)*hs + d^2*hx
end Q484.CrystalFull
