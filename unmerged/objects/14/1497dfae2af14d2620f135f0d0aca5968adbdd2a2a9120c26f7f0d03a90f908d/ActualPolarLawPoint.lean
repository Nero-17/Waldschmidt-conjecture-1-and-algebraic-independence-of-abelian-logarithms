import Q484.HeightFull.MarkedUnitPointSlope
import Q484.HeightFull.ActualPolarLawVieta
namespace Q484.HeightFull
open WeierstrassCurve.Affine
set_option maxHeartbeats 1600000
open scoped Classical

theorem actualPolarLawLine {g₂ g₃ x y X Y : ℂ}
    (h : (markedShort g₂ g₃).Nonsingular x y)
    (k : (markedShort g₂ g₃).Nonsingular X Y)
    (hne : x ≠ X) (l c : ℂ) (hp : l*x-c*y = 1) (hq : l*X-c*Y = 1) :
    let R := -(Point.some x y h + Point.some X Y k)
    l * markedX R - c * (markedY R / 2) = 1 := by
  intro R
  have hm : c*((y-Y)/(x-X)) = l := by
    rw [← mul_div_assoc, div_eq_iff (sub_ne_zero.mpr hne)]
    linear_combination hq - hp
  unfold R
  rw [Point.add_of_X_ne hne,Point.neg_some]
  simp only [markedY,markedX,addY,negY,negAddY,addX,slope_of_X_ne hne,markedShort]
  linear_combination hp + (x - (((y-Y)/(x-X))^2-x-X))*hm

theorem actualPolarLawRootUnique (D E F G s t r u : ℂ)
    (hs : D*s^3 + E*s^2 + F*s - G = 0)
    (ht : D*t^3 + E*t^2 + F*t - G = 0)
    (hr : D*r^3 + E*r^2 + F*r - G = 0)
    (st : s ≠ t) (sr : s ≠ r) (tr : t ≠ r)
    (hd : D ≠ 0) (hu : D*(s+t+u)+E = 0) : u = r := by
  have divdiff (v : ℂ) (hv : D*v^3 + E*v^2 + F*v - G = 0)
      (hne : s ≠ v) : D*(s^2+s*v+v^2)+E*(s+v)+F = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination hs - hv
  have sum : D*(s+t+r)+E = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr tr)
    linear_combination divdiff t ht st - divdiff r hr sr
  apply mul_left_cancel₀ hd
  linear_combination hu - sum

theorem actualPolarLawPointRoot {g₂ g₃ : ℂ} (P : (markedShort g₂ g₃).Point)
    (l c : ℂ) (hy : markedY P / 2 ≠ 0)
    (line : l * markedX P - c * (markedY P / 2) = 1) :
    let s := -markedX P / (markedY P / 2)
    let a := (markedShort g₂ g₃).a₄
    let b := (markedShort g₂ g₃).a₆
    (1+a*l^2+b*l^3)*s^3 + (2*a*l*c+3*b*l^2*c)*s^2 +
      (a*c^2+3*b*l*c^2-l)*s - c*(1-b*c^2) = 0 := by
  cases P with
  | zero => simp [markedY] at hy
  | some x y h =>
    simp only [markedY,markedX,mul_div_cancel_left₀ _ (two_ne_zero : (2:ℂ) ≠ 0)] at hy line ⊢
    have hw : l * (-x / y) + c = -1 / y := by
      field_simp
      linear_combination -line
    rw [← actualPolarLawExpand,hw]
    have eq := (equation_iff _ _).mp h.1
    simp only [markedShort] at eq ⊢
    field_simp
    first | linear_combination eq | linear_combination 4*eq | linear_combination -4*eq | linear_combination -eq

#print axioms actualPolarLawLine
#print axioms actualPolarLawPointRoot
end Q484.HeightFull

