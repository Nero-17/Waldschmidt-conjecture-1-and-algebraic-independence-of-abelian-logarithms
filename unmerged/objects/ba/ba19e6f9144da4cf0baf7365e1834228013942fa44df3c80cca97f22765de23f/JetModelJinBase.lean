import Q484.CrystalFull.JetModelJinSec
namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve WeierstrassCurve.Affine Polynomial
set_option maxHeartbeats 1400000
variable {k : Type} [Field k] [DecidableEq k] (D : WeierstrassCurve k)

private theorem doubleAux (x v d a c : k) (hd : d ≠ 0) :
    (x-((v/d)^2+a*(v/d)-c-x-x))*d^2 = (3*x+c)*d^2-a*v*d-v^2 := by
  field_simp
  ring

theorem jetModelJinDouble (x y : k) (h : D.toAffine.Nonsingular x y)
    (d : 2*y+D.a₁*x+D.a₃ ≠ 0) :
    let P : D.toAffine.Point := Point.some x y h
    let v := 3*x^2+2*D.a₂*x+D.a₄-D.a₁*y
    let r := x-affineCoords D.toAffine (P+P) false
    r*(2*y+D.a₁*x+D.a₃)^2 = D.Ψ₃.eval x ∧
      affineCoords D.toAffine (P+P) true = -y+v/(2*y+D.a₁*x+D.a₃)*r-
      D.a₁*affineCoords D.toAffine (P+P) false-D.a₃ := by
  let P : D.toAffine.Point := Point.some x y h
  have ne : P ≠ -P := by
    intro e
    apply d
    apply (jetModelNotTwo D x y h).mp
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp e
  obtain ⟨a,b⟩ := trace_slope_ball_sum D.toAffine P P (by simp [P]) (by simp [P]) ne
  have g : y - D.toAffine.negY x y = 2*y+D.a₁*x+D.a₃ := by rw [negY]; ring
  have j : y ≠ D.toAffine.negY x y := sub_ne_zero.mp (g.symm ▸ d)
  change affineCoords D.toAffine (P+P) false = D.toAffine.addX x x (D.toAffine.slope x x y y) at a
  change affineCoords D.toAffine (P+P) true = D.toAffine.addY x x y (D.toAffine.slope x x y y) at b
  dsimp only
  rw [b,a,addY,negAddY,negY,addX,slope_of_Y_ne rfl j,g,jetModelThirdIdentity D x y h]
  dsimp only [WeierstrassCurve.toAffine]
  constructor
  · exact doubleAux _ _ _ _ _ d
  · ring

private theorem thirdAux (r t a d v s c : k) (nd : d ≠ 0) (hr : r*d^2 = c)
    (hs : s*r = d-(v/d+a)*r) (ht : r*t = v-d*s) :
    t*c^2 = d^2*((2*v+a*d)*c-d^4) := by
  rw [← hr]
  have e : r^2*t = (2*v+a*d)*r-d^2 := by
    linear_combination r*ht - d*hs + r*(div_mul_cancel₀ v nd)
  linear_combination d^4*e

theorem jetModelJinTriple (x y : k) (h : D.toAffine.Nonsingular x y)
    (d : 2*y+D.a₁*x+D.a₃ ≠ 0) (c : D.Ψ₃.eval x ≠ 0) :
    let P : D.toAffine.Point := Point.some x y h
    (x-affineCoords D.toAffine (P+P+P) false)*(D.Ψ₃.eval x)^2 =
      (2*y+D.a₁*x+D.a₃)^2*D.preΨ₄.eval x := by
  let P : D.toAffine.Point := Point.some x y h
  obtain ⟨a,b⟩ := jetModelJinDouble D x y h d
  have ne : affineCoords D.toAffine (P+P) false ≠ x := by
    intro e
    apply c
    rw [← a,e,sub_self,zero_mul]
  have nz : P+P ≠ 0 := by rw [← two_smul ℕ P]; exact mt (jetModelNotTwo D x y h).mp d
  dsimp only
  rw [jetModelFourthIdentity D x y h]
  refine thirdAux _ _ _ _ _ _ _ d a ?_ (jetModelJinSec D x y h (P+P) nz ne)
  rw [jetSec]
  change (affineCoords D.toAffine (P+P) true-y)/(affineCoords D.toAffine (P+P) false-x)*
    (x-affineCoords D.toAffine (P+P) false) = _
  rw [← neg_sub (affineCoords D.toAffine (P+P) false) x,mul_neg,div_mul_cancel₀ _ (sub_ne_zero.mpr ne),b]
  ring
end Q484.CrystalFull
