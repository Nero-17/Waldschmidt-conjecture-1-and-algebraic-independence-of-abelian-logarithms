import Q484.HeightFull.ActualPolarLawParam
open CategoryTheory AlgebraicGeometry
namespace Q484.HeightFull.ActualVectorAtlas
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {S X D : Scheme.{0}} {U V : S.Opens}
variable {π : X ⟶ S} {f g : D ⟶ X} {B : D.Opens}
set_option quotPrecheck false
local notation "Z₀" => Spec (.of ℂ)
local notation "ε" => (Scheme.ΓSpecIso (.of ℂ)).hom

theorem polarLawVUUShared (c : Correction U V π f g B)
    (p : B.toScheme ⟶ V.toScheme) (q : B.toScheme ⟶ U.toScheme)
    (r : B.toScheme ⟶ U.toScheme)
    (hf : c.first = .inr p) (hg : c.secondInput = .inl q)
    (s : Γ(V.toScheme,⊤)) (w A E : Γ(B.toScheme,⊤))
    (law : ∀ (φ : Γ(B.toScheme,⊤) →+* ℂ) (m j : ℂ),
      m*(φ (p.appTop s)-φ A*φ w) = -1-φ E*φ w →
      φ (p.appTop s)*j = 1 → -m-j=φ c.value)
    (sum : D ⟶ S) (test : (Z₀ ⟶ D) → Prop) (m : (Z₀ ⟶ D) → ℂ)
    (read : ∀ a : Z₀ ⟶ B.toScheme, test (a ≫ B.ι) →
      ∃ x y X' Y : ℂ, m (a ≫ B.ι) = (y-Y)/(x-X') ∧ x ≠ X' ∧ y ≠ 0 ∧
        -x/y ≠ 0 ∧ ε (a.appTop (p.appTop s)) = -x/y ∧
        ε (a.appTop w) = -1/y ∧ ε (a.appTop A) = X' ∧ ε (a.appTop E) = Y) :
    ∀ a : Z₀ ⟶ B.toScheme, test (a ≫ B.ι) →
      ε (a.appTop c.value) =
        -m (a ≫ B.ι) + polarShift (U:=U) (V:=V) (.inl r) (polarCoordinate (V:=V) s ((a ≫ B.ι) ≫ sum))⁻¹ -
        polarShift c.first (polarCoordinate (V:=V) s (((a ≫ B.ι) ≫ f) ≫ π))⁻¹ -
        polarShift c.secondInput (polarCoordinate (V:=V) s (((a ≫ B.ι) ≫ g) ≫ π))⁻¹ := by
  intro a ha
  obtain ⟨x,y,X',Y,hm,hne,hy,hn,hs,hw,hA,hE⟩ := read a ha
  have hp := c.first_eq
  rw [hf] at hp
  change p ≫ V.ι = _ at hp
  have hparam := polarCoordinate_read (V:=V) s (a ≫ p)
  rw [Category.assoc,hp,← Category.assoc,← Category.assoc,Scheme.Hom.comp_appTop,CommRingCat.comp_apply,hs] at hparam
  have e := law ((ε).hom.comp a.appTop.hom) ((y-Y)/(x-X')) (-x/y)⁻¹
  simp only [RingHom.comp_apply,hs,hw,hA,hE] at e
  have he := e (by
    have h := sub_ne_zero.mpr hne
    field_simp
    <;> ring) (mul_inv_cancel₀ hn)
  rw [hf,hg,hm,← hparam]
  simpa only [polarShift,add_zero,sub_zero] using he.symm
#print axioms polarLawVUUShared

theorem polarLawUVUShared (c : Correction U V π f g B)
    (p : B.toScheme ⟶ U.toScheme) (q : B.toScheme ⟶ V.toScheme)
    (r : B.toScheme ⟶ U.toScheme)
    (hf : c.first = .inl p) (hg : c.secondInput = .inr q)
    (s : Γ(V.toScheme,⊤)) (w A E : Γ(B.toScheme,⊤))
    (law : ∀ (φ : Γ(B.toScheme,⊤) →+* ℂ) (m j : ℂ),
      m*(φ (q.appTop s)-φ A*φ w) = -1-φ E*φ w →
      φ (q.appTop s)*j = 1 → -m-j=φ c.value)
    (sum : D ⟶ S) (test : (Z₀ ⟶ D) → Prop) (m : (Z₀ ⟶ D) → ℂ)
    (read : ∀ a : Z₀ ⟶ B.toScheme, test (a ≫ B.ι) →
      ∃ x y X' Y : ℂ, m (a ≫ B.ι) = (y-Y)/(x-X') ∧ x ≠ X' ∧ Y ≠ 0 ∧
        -X'/Y ≠ 0 ∧ ε (a.appTop (q.appTop s)) = -X'/Y ∧
        ε (a.appTop w) = -1/Y ∧ ε (a.appTop A) = x ∧ ε (a.appTop E) = y) :
    ∀ a : Z₀ ⟶ B.toScheme, test (a ≫ B.ι) →
      ε (a.appTop c.value) =
        -m (a ≫ B.ι) + polarShift (U:=U) (V:=V) (.inl r) (polarCoordinate (V:=V) s ((a ≫ B.ι) ≫ sum))⁻¹ -
        polarShift c.first (polarCoordinate (V:=V) s (((a ≫ B.ι) ≫ f) ≫ π))⁻¹ -
        polarShift c.secondInput (polarCoordinate (V:=V) s (((a ≫ B.ι) ≫ g) ≫ π))⁻¹ := by
  intro a ha
  obtain ⟨x,y,X',Y,hm,hne,hy,hn,hs,hw,hA,hE⟩ := read a ha
  have hp := c.second_eq
  rw [hg] at hp
  change q ≫ V.ι = _ at hp
  have hparam := polarCoordinate_read (V:=V) s (a ≫ q)
  rw [Category.assoc,hp,← Category.assoc,← Category.assoc,Scheme.Hom.comp_appTop,CommRingCat.comp_apply,hs] at hparam
  have e := law ((ε).hom.comp a.appTop.hom) ((y-Y)/(x-X')) (-X'/Y)⁻¹
  simp only [RingHom.comp_apply,hs,hw,hA,hE] at e
  have he := e (by
    have h := sub_ne_zero.mpr hne
    field_simp
    <;> ring) (mul_inv_cancel₀ hn)
  rw [hf,hg,hm,← hparam]
  simpa only [polarShift,add_zero,sub_zero] using he.symm
#print axioms polarLawUVUShared
end Q484.HeightFull.ActualVectorAtlas
