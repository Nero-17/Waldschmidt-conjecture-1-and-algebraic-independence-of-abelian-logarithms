import Q484.HeightFull.ActualPolarLawDenseValues
import Q484.HeightFull.MarkedUnitPointSlope
open CategoryTheory AlgebraicGeometry WeierstrassCurve.Affine
namespace Q484.HeightFull.ActualVectorAtlas
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {S X D T : Scheme.{0}} {U V : S.Opens}
variable {π : X ⟶ S} {f g : D ⟶ X} {B : D.Opens}

theorem polarLawUUVLine {g₂ g₃ x y X' Y : ℂ}
    [(markedShort g₂ g₃).IsElliptic]
    (p : (markedShort g₂ g₃).Nonsingular x y)
    (q : (markedShort g₂ g₃).Nonsingular X' Y) (hne : x ≠ X') :
    let R := Point.some x y p + Point.some X' Y q
    ((y-Y)/(x-X')) * (markedX R - x) = -(markedY R / 2) - y := by
  intro R
  unfold R
  rw [Point.add_of_X_ne hne]
  simp only [markedY,markedX,addY,negY,negAddY,addX,slope_of_X_ne hne,markedShort]
  ring

theorem polarLawUUVRead
    (patch : Correction U V π f g B)
    (r : B.toScheme ⟶ V.toScheme)
    (a : T ⟶ B.toScheme) (ev : Γ(T,⊤) →+* ℂ)
    (s w x₀ y₀ : Γ(T,⊤))
    (law : ∀ m i j k : ℂ,
      m * (ev s - ev x₀ * ev w) = 1 - ev y₀ * ev w → ev s * k = 1 →
      ev (a.appTop patch.value) = -m + polarShift (U := U) (V := V) (.inr (a ≫ r)) k -
        polarShift (restrictInput U V a patch.first) i -
        polarShift (restrictInput U V a patch.secondInput) j)
    {g₂ g₃ x y X' Y : ℂ} [(markedShort g₂ g₃).IsElliptic]
    (p : (markedShort g₂ g₃).Nonsingular x y)
    (q : (markedShort g₂ g₃).Nonsingular X' Y) (hne : x ≠ X')
    (hx : ev x₀ = x) (hy : ev y₀ = y) :
    let R := Point.some x y p + Point.some X' Y q
    let Z := markedY R / 2
    let k := -markedX R / Z
    Z ≠ 0 → k ≠ 0 → ev s = k → ev w = -1 / Z →
    ev (a.appTop patch.value) = -((y-Y)/(x-X')) +
      polarShift (U := U) (V := V) (.inr (a ≫ r)) k⁻¹ -
      polarShift (restrictInput U V a patch.first) (-x/y)⁻¹ -
      polarShift (restrictInput U V a patch.secondInput) (-X'/Y)⁻¹ := by
  intro R Z k hZ hk hs hw
  apply law
  · rw [hs,hw,hx,hy]
    have h : ((y-Y)/(x-X')) * (markedX R - x) = -Z - y := polarLawUUVLine p q hne
    unfold k
    apply mul_right_cancel₀ hZ
    rw [sub_mul,one_mul,mul_assoc,sub_mul,div_mul_cancel₀ _ hZ,
      mul_assoc,div_mul_cancel₀ _ hZ,mul_assoc,div_mul_cancel₀ _ hZ]
    linear_combination -h
  · rw [hs,mul_inv_cancel₀ hk]

#print axioms polarLawUUVRead
end Q484.HeightFull.ActualVectorAtlas
