import Q484.HeightFull.ActualPolarLawPoint
namespace Q484.HeightFull
open WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 1200000

theorem actualPolarLawIdentify {g₂ g₃ x y X Y : ℂ}
    (h : (markedShort g₂ g₃).Nonsingular x y)
    (k : (markedShort g₂ g₃).Nonsingular X Y)
    (hne : x ≠ X) (l c u : ℂ) (hp : l*x-c*y = 1) (hq : l*X-c*Y = 1)
    (hy : y ≠ 0) (hY : Y ≠ 0) :
    let R := -(Point.some x y h + Point.some X Y k)
    let s := -x/y
    let t := -X/Y
    let r := -markedX R / (markedY R / 2)
    let a := (markedShort g₂ g₃).a₄
    let b := (markedShort g₂ g₃).a₆
    markedY R / 2 ≠ 0 → s ≠ t → s ≠ r → t ≠ r →
    1+a*l^2+b*l^3 ≠ 0 →
    (1+a*l^2+b*l^3)*(s+t+u) + (2*a*l*c+3*b*l^2*c) = 0 →
    u = r := by
  intro R s t r a b hr st sr tr hd hu
  have first : markedY (Point.some x y h) / 2 = y := by
    simp only [markedY]; ring
  have second : markedY (Point.some X Y k) / 2 = Y := by
    simp only [markedY]; ring
  have hs := actualPolarLawPointRoot (Point.some x y h) l c
    (by rw [first]; exact hy) (by rw [first]; exact hp)
  have ht := actualPolarLawPointRoot (Point.some X Y k) l c
    (by rw [second]; exact hY) (by rw [second]; exact hq)
  rw [first] at hs
  rw [second] at ht
  exact actualPolarLawRootUnique (1+a*l^2+b*l^3) (2*a*l*c+3*b*l^2*c)
    (a*c^2+3*b*l*c^2-l) (c*(1-b*c^2)) s t r u hs ht
    (actualPolarLawPointRoot R l c hr (actualPolarLawLine h k hne l c hp hq))
    st sr tr hd hu

#print axioms actualPolarLawIdentify
end Q484.HeightFull
