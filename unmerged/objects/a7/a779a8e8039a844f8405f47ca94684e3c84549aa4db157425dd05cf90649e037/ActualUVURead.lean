import Q484.HeightFull.ActualPolarLawDenseValues
open CategoryTheory AlgebraicGeometry
namespace Q484.HeightFull.ActualVectorAtlas
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {S X D T : Scheme.{0}} {U V : S.Opens}
variable {π : X ⟶ S} {f g : D ⟶ X} {B : D.Opens}

theorem polarLawVUURead (patch : Correction U V π f g B)
    (p : B.toScheme ⟶ V.toScheme) (q : B.toScheme ⟶ U.toScheme)
    (r : B.toScheme ⟶ U.toScheme)
    (hf : patch.first = .inr p) (hg : patch.secondInput = .inl q)
    (s : Γ(V.toScheme,⊤)) (w A E : Γ(B.toScheme,⊤))
    (law : ∀ (φ : Γ(B.toScheme,⊤) →+* ℂ) (L M : ℂ),
      φ (p.appTop s) = L*φ w → M*φ w = -1 → L ≠ φ A →
      -((M-φ E)/(L-φ A))-1/φ (p.appTop s)=φ patch.value)
    (a : T ⟶ B.toScheme) (ev : Γ(T,⊤) →+* ℂ)
    (x y X' Y z : ℂ) (hne : x ≠ X') (hy : y ≠ 0)
    (hs : ev (a.appTop (p.appTop s)) = -x/y)
    (hw : ev (a.appTop w) = -1/y)
    (hA : ev (a.appTop A) = X') (hE : ev (a.appTop E) = Y) :
    ev (a.appTop patch.value) = -((y-Y)/(x-X')) +
      polarShift (U := U) (V := V) (.inl (a ≫ r)) z⁻¹ -
      polarShift (restrictInput U V a patch.first) (-x/y)⁻¹ -
      polarShift (restrictInput U V a patch.secondInput) (-X'/Y)⁻¹ := by
  have h := law (ev.comp a.appTop.hom) x y
  simp only [RingHom.comp_apply,CommRingCat.hom_apply,hs,hw,hA,hE] at h
  have eq := h (by field_simp) (by field_simp) hne
  rw [hf,hg]
  simpa only [restrictInput,polarShift,add_zero,sub_zero,one_div] using eq.symm

#print axioms polarLawVUURead

theorem polarLawUVURead (patch : Correction U V π f g B)
    (p : B.toScheme ⟶ U.toScheme) (q : B.toScheme ⟶ V.toScheme)
    (r : B.toScheme ⟶ U.toScheme)
    (hf : patch.first = .inl p) (hg : patch.secondInput = .inr q)
    (s : Γ(V.toScheme,⊤)) (w A E : Γ(B.toScheme,⊤))
    (law : ∀ (φ : Γ(B.toScheme,⊤) →+* ℂ) (L M : ℂ),
      φ (q.appTop s) = L*φ w → M*φ w = -1 → L ≠ φ A →
      -((φ E-M)/(φ A-L))-1/φ (q.appTop s)=φ patch.value)
    (a : T ⟶ B.toScheme) (ev : Γ(T,⊤) →+* ℂ)
    (x y X' Y z : ℂ) (hne : x ≠ X') (hy : Y ≠ 0)
    (hs : ev (a.appTop (q.appTop s)) = -X'/Y)
    (hw : ev (a.appTop w) = -1/Y)
    (hA : ev (a.appTop A) = x) (hE : ev (a.appTop E) = y) :
    ev (a.appTop patch.value) = -((y-Y)/(x-X')) +
      polarShift (U := U) (V := V) (.inl (a ≫ r)) z⁻¹ -
      polarShift (restrictInput U V a patch.first) (-x/y)⁻¹ -
      polarShift (restrictInput U V a patch.secondInput) (-X'/Y)⁻¹ := by
  have h := law (ev.comp a.appTop.hom) X' Y
  simp only [RingHom.comp_apply,CommRingCat.hom_apply,hs,hw,hA,hE] at h
  have eq := h (by field_simp) (by field_simp) hne.symm
  rw [hf,hg]
  simpa only [restrictInput,polarShift,add_zero,sub_zero,one_div] using eq.symm

#print axioms polarLawUVURead
end Q484.HeightFull.ActualVectorAtlas
