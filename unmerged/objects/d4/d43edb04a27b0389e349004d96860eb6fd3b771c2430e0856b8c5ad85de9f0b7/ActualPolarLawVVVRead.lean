import Q484.HeightFull.ActualPolarLawByValues
open CategoryTheory AlgebraicGeometry
namespace Q484.HeightFull.ActualVectorAtlas
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {S X D T : Scheme.{0}} {U V : S.Opens}
variable {π : X ⟶ S} {f g : D ⟶ X} {B : D.Opens}

theorem polarLawVVVRead
    (patch : Correction U V π f g B)
    (p q r : B.toScheme ⟶ V.toScheme)
    (hf : patch.first = .inr p) (hg : patch.secondInput = .inr q)
    (s : Γ(V.toScheme,⊤)) (l c : Γ(B.toScheme,⊤))
    (law : ∀ (φ : Γ(B.toScheme,⊤) →+* ℂ) (m i j k : ℂ),
      φ c*m = φ l → φ (p.appTop s)*i = 1 →
      φ (q.appTop s)*j = 1 → φ (r.appTop s)*k = 1 →
      φ patch.value = -m+k-i-j)
    (a : T ⟶ B.toScheme) (ev : Γ(T,⊤) →+* ℂ)
    (x y X' Y z : ℂ) (hne : x ≠ X') (hy : y ≠ 0) (hY : Y ≠ 0)
    (hi : ev (a.appTop (p.appTop s)) = -x/y)
    (hj : ev (a.appTop (q.appTop s)) = -X'/Y)
    (hk : ev (a.appTop (r.appTop s)) = z)
    (ni : -x/y ≠ 0) (nj : -X'/Y ≠ 0) (nk : z ≠ 0)
    (hw : -1/y = ev (a.appTop l)*(-x/y)+ev (a.appTop c))
    (hv : -1/Y = ev (a.appTop l)*(-X'/Y)+ev (a.appTop c)) :
    ev (a.appTop patch.value) = -((y-Y)/(x-X')) +
      polarShift (U := U) (V := V) (.inr (a ≫ r)) z⁻¹ -
      polarShift (restrictInput U V a patch.first) (-x/y)⁻¹ -
      polarShift (restrictInput U V a patch.secondInput) (-X'/Y)⁻¹ := by
  rw [hf,hg]
  field_simp at hw hv
  apply law (ev.comp a.appTop.hom)
  · change ev (a.appTop c) * ((y-Y)/(x-X')) = ev (a.appTop l)
    rw [← mul_div_assoc, div_eq_iff (sub_ne_zero.mpr hne)]
    linear_combination hv - hw
  · exact (congrArg (fun t => t * (-x/y)⁻¹) hi).trans (mul_inv_cancel₀ ni)
  · exact (congrArg (fun t => t * (-X'/Y)⁻¹) hj).trans (mul_inv_cancel₀ nj)
  · exact (congrArg (fun t => t * z⁻¹) hk).trans (mul_inv_cancel₀ nk)

#print axioms polarLawVVVRead
end Q484.HeightFull.ActualVectorAtlas
