import Q484.HeightFull.ActualPolarLawByValues
open CategoryTheory AlgebraicGeometry
namespace Q484.HeightFull.ActualVectorAtlas
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {S X D T : Scheme.{0}} {U V : S.Opens}
variable {π : X ⟶ S} {f g : D ⟶ X} {B : D.Opens}

theorem polarLawUUURead
    (patch : Correction U V π f g B)
    (p q r : B.toScheme ⟶ U.toScheme)
    (hf : patch.first = .inl p) (hg : patch.secondInput = .inl q)
    (ξ yCoord : Γ(U.toScheme,⊤))
    (law : patch.value * (q.appTop ξ-p.appTop ξ) = p.appTop yCoord-q.appTop yCoord)
    (a : T ⟶ B.toScheme) (ev : Γ(T,⊤) →+* ℂ)
    (x y X' Y z : ℂ) (hne : x ≠ X')
    (hx : ev (a.appTop (p.appTop ξ)) = x)
    (hy : ev (a.appTop (p.appTop yCoord)) = y)
    (hX : ev (a.appTop (q.appTop ξ)) = X')
    (hY : ev (a.appTop (q.appTop yCoord)) = Y) :
    ev (a.appTop patch.value) = -((y-Y)/(x-X')) +
      polarShift (U := U) (V := V) (.inl (a ≫ r)) z⁻¹ -
      polarShift (restrictInput U V a patch.first) (-x/y)⁻¹ -
      polarShift (restrictInput U V a patch.secondInput) (-X'/Y)⁻¹ := by
  have H := congrArg (fun t => ev (a.appTop t)) law
  simp only [map_mul,map_sub,hx,hy,hX,hY] at H
  simp only [hf,hg,restrictInput,polarShift,add_zero,sub_zero]
  rw [← neg_div]
  apply (eq_div_iff (sub_ne_zero.mpr hne)).mpr
  linear_combination -H

#print axioms polarLawUUURead
end Q484.HeightFull.ActualVectorAtlas
