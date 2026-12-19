import Q484.HeightFull.ActualUUVRead
open CategoryTheory AlgebraicGeometry WeierstrassCurve.Affine
namespace Q484.HeightFull.ActualVectorAtlas
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
variable {S X D L : Scheme.{0}} {U V : S.Opens}
variable {π : X ⟶ S} {f g : D ⟶ X} {C : D.Opens}
set_option quotPrecheck false
local notation "Z₀" => Spec (.of ℂ)

theorem polarLawUUVShared {g₂ g₃ : ℂ} [(markedShort g₂ g₃).IsElliptic]
    (e : Correction U V π f g C)
    (p : C.toScheme ⟶ L) (h : L ⟶ V.toScheme)
    (sum : D ⟶ S) (hq : (p ≫ h) ≫ V.ι = C.ι ≫ sum)
    (s : Γ(V.toScheme,⊤)) (W A B : Γ(L,⊤))
    (test : (Z₀ ⟶ D) → Prop) (m : (Z₀ ⟶ D) → ℂ) (param : (Z₀ ⟶ S) → ℂ)
    (read : ∀ x : Z₀ ⟶ V.toScheme,
      (Scheme.ΓSpecIso (.of ℂ)).hom (x.appTop s) = param (x ≫ V.ι))
    (law : ∀ {T : Scheme.{0}} (r : T ⟶ C.toScheme) (φ : Γ(T,⊤) →+* ℂ) (m i j k : ℂ),
          let ψ := φ.comp (r ≫ p).appTop.hom
          m * (ψ (h.appTop s) - ψ A * ψ W) = 1 - ψ B * ψ W → ψ (h.appTop s) * k = 1 →
          φ (r.appTop e.value) = -m + polarShift
            (Sum.inr (r ≫ p ≫ h) : Input U V T) k -
            polarShift (restrictInput U V r e.first) i -
            polarShift (restrictInput U V r e.secondInput) j)
    (points : ∀ w : Z₀ ⟶ C.toScheme, test (w ≫ C.ι) →
      let ψ := (Scheme.ΓSpecIso (.of ℂ)).hom.hom.comp (w ≫ p).appTop.hom
      ∃ (x y X' Y : ℂ) (a : (markedShort g₂ g₃).Nonsingular x y)
        (b : (markedShort g₂ g₃).Nonsingular X' Y),
        let R := Point.some x y a + Point.some X' Y b
        let Z := markedY R / 2
        x ≠ X' ∧ Z ≠ 0 ∧ -markedX R / Z ≠ 0 ∧ ψ A = x ∧ ψ B = y ∧
        ψ (h.appTop s) = -markedX R / Z ∧ ψ W = -1 / Z ∧
        m (w ≫ C.ι) = (y-Y)/(x-X')) :
    ∀ w : Z₀ ⟶ C.toScheme, test (w ≫ C.ι) →
      (Scheme.ΓSpecIso (.of ℂ)).hom (w.appTop e.value) =
        -m (w ≫ C.ι) + polarShift (U := U) (V := V) (.inr (p ≫ h)) (param ((w ≫ C.ι) ≫ sum))⁻¹ -
        polarShift e.first (param (((w ≫ C.ι) ≫ f) ≫ π))⁻¹ -
        polarShift e.secondInput (param (((w ≫ C.ι) ≫ g) ≫ π))⁻¹ := by
  intro w ht
  obtain ⟨x,y,X',Y,a,b,hne,hZ,hk,hx,hy,hs,hw,hm⟩ := points w ht
  let R := Point.some x y a + Point.some X' Y b
  let Z := markedY R / 2
  have out : param ((w ≫ C.ι) ≫ sum) = -markedX R / Z := by
    rw [Category.assoc,← hq,← Category.assoc,← read,← Category.assoc]
    exact hs
  have shift (z : Input U V C.toScheme) (v : ℂ) :
      polarShift (restrictInput U V w z) v = polarShift z v := by cases z <;> rfl
  have eq := law w (Scheme.ΓSpecIso (.of ℂ)).hom.hom (m (w ≫ C.ι))
    (param (((w ≫ C.ι) ≫ f) ≫ π))⁻¹ (param (((w ≫ C.ι) ≫ g) ≫ π))⁻¹
    (param ((w ≫ C.ι) ≫ sum))⁻¹
  simp only [shift] at eq
  apply eq
  · rw [hm,hs,hx,hy,hw]
    have H : ((y-Y)/(x-X')) * (markedX R - x) = -Z - y := polarLawUUVLine a b hne
    apply mul_right_cancel₀ hZ
    rw [sub_mul,one_mul,mul_assoc,sub_mul,div_mul_cancel₀ _ hZ,
      mul_assoc,div_mul_cancel₀ _ hZ,mul_assoc,div_mul_cancel₀ _ hZ]
    linear_combination -H
  · rw [hs,out]
    exact mul_inv_cancel₀ hk

#print axioms polarLawUUVShared
end Q484.HeightFull.ActualVectorAtlas
