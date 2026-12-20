import Mathlib
namespace Q484.Height
open WeierstrassCurve.Affine
variable {K : Type*} [Field K] [DecidableEq K]
set_option maxHeartbeats 3000000
theorem longBallVieta (E : WeierstrassCurve.Affine K) (x y u v l c : K)
    (hxy : E.Nonsingular x y) (huv : E.Nonsingular u v) (hy : y ≠ 0) (hv : v ≠ 0)
    (hn : ¬(x=u ∧ y=E.negY u v))
    (h₁ : 1/y=l*(x/y)+c) (h₂ : 1/v=l*(u/v)+c)
    (hc : c ≠ 0) (hs : c*E.slope x u y v = -l)
    (hd : 1+E.a₂*l+E.a₄*l^2+E.a₆*l^3 ≠ 0) :
    let X := E.addX x u (E.slope x u y v)
    let Y := E.negAddY x u y (E.slope x u y v)
    Y ≠ 0 ∧ 1/Y=l*(X/Y)+c ∧
      (1+E.a₂*l+E.a₄*l^2+E.a₆*l^3)*(X/Y+x/y+u/v) =
      -(E.a₂*c+2*E.a₄*l*c+3*E.a₆*l^2*c-E.a₁*l-E.a₃*l^2) := by
  intro X Y
  field_simp at h₁ h₂
  have cx : c*y = 1-l*x := by linear_combination -h₁
  have cu : c*v = 1-l*u := by linear_combination -h₂
  have cy : c*Y = 1-l*X := by
    unfold Y negAddY
    rw [mul_add,← mul_assoc,hs,cx]
    unfold X
    ring
  let A := c^2*E.a₂-l^2+E.a₁*c*l
  let B := c^2*E.a₄+2*l-E.a₁*c+E.a₃*l*c
  let C := c^2*E.a₆-1-E.a₃*c
  have root (a b : K) (he : E.Nonsingular a b) (h : c*b=1-l*a) :
      c^2*a^3+A*a^2+B*a+C=0 := by
    have e := he.1
    rw [equation_iff] at e
    unfold A B C
    linear_combination -c^2*e + (c*b+1-l*a+E.a₁*c*a+E.a₃*c)*h
  have r := root x y hxy cx
  have s : c^2*(x+u+X) = -A := by
    unfold X addX A
    linear_combination (c*E.slope x u y v-l+E.a₁*c)*hs
  have t : c^2*(x^2+x*u+u^2)+A*(x+u)+B = 0 := by
    by_cases e : x=u
    · have ne : y ≠ E.negY u v := fun h => hn ⟨e,h⟩
      have ev : y = v := mul_left_cancel₀ hc (by rw [cx,cu,e])
      rw [slope_of_Y_ne e ne,← mul_div_assoc] at hs
      rw [← ev,← e] at ne
      have ht := (div_eq_iff (sub_ne_zero.mpr ne)).mp hs
      rw [negY] at ht
      rw [← e]
      unfold A B
      linear_combination c*ht + (E.a₁*c-2*l)*cx
    · apply mul_left_cancel₀ (sub_ne_zero.mpr e)
      linear_combination r - root u v huv cu
  have pair : c^2*(x*u+x*X+u*X)=B := by linear_combination (x+u)*s-t
  have prod : c^2*x*u*X = -C := by linear_combination r - x^2*s + x*pair
  let D := 1+E.a₂*l+E.a₄*l^2+E.a₆*l^3
  have den : D = (1-l*x)*(1-l*u)*(1-l*X) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hc)
    unfold D
    unfold A at s
    unfold B at pair
    unfold C at prod
    linear_combination l*s-l^2*pair+l^3*prod
  rw [← cx,← cu,← cy] at den
  have hY : Y ≠ 0 := by
    intro e
    apply hd
    change D = 0
    rw [den,e,mul_zero,mul_zero]
  refine ⟨hY,?_,?_⟩
  · field_simp
    linear_combination -cy
  change D * _ = _
  rw [den,show c*y*(c*v)*(c*Y)*(X/Y+x/y+u/v) =
    c*(X*(c*y)*(c*v)+x*(c*v)*(c*Y)+u*(c*y)*(c*Y)) by field_simp; ring,cx,cu,cy]
  apply mul_left_cancel₀ hc
  unfold A at s
  unfold B at pair
  unfold C at prod
  linear_combination s-2*l*pair+3*l^2*prod
#print axioms longBallVieta
end Q484.Height

