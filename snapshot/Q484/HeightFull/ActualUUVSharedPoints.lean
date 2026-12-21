import Q484.HeightFull.ActualUUVShared
import Q484.HeightFull.ActualUUUSlope
open CategoryTheory AlgebraicGeometry WeierstrassCurve.Affine Q484.Geometry
namespace Q484.HeightFull.ActualVectorAtlas
open scoped Classical CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option quotPrecheck false
local notation "Z₀" => Spec (.of ℂ)

theorem polarLawUUVSharedPoints {K : Type} [Field K] [Algebra K ℂ] {E : AbelianVariety K}
    {D L : Scheme.{0}} {U V : E.variety.left.Opens} {C : D.Opens}
    {g₂ g₃ : ℂ} [(markedShort g₂ g₃).IsElliptic]
    (O : E.variety.left.Opens) (f g : D ⟶ E.variety.left)
    (u : E.pointsOver ℂ ≃+ (markedShort g₂ g₃).Point)
    (e : Correction U V (𝟙 E.variety.left) f g C)
    (p : C.toScheme ⟶ L) (h : L ⟶ V.toScheme)
    (sum : D ⟶ E.variety.left) (hq : (p ≫ h) ≫ V.ι = C.ι ≫ sum)
    (s : Γ(V.toScheme,⊤)) (W A B : Γ(L,⊤))
    (param : (Z₀ ⟶ E.variety.left) → ℂ)
    (read : ∀ x : Z₀ ⟶ V.toScheme,
      (Scheme.ΓSpecIso (.of ℂ)).hom (x.appTop s) = param (x ≫ V.ι))
    (law : ∀ {T : Scheme.{0}} (r : T ⟶ C.toScheme) (φ : Γ(T,⊤) →+* ℂ) (m i j k : ℂ),
          let ψ := φ.comp (r ≫ p).appTop.hom
          m * (ψ (h.appTop s) - ψ A * ψ W) = 1 - ψ B * ψ W → ψ (h.appTop s) * k = 1 →
          φ (r.appTop e.value) = -m + polarShift
            (Sum.inr (r ≫ p ≫ h) : Input U V T) k -
            polarShift (restrictInput U V r e.first) i -
            polarShift (restrictInput U V r e.secondInput) j)
    (points : ∀ (w : Z₀ ⟶ C.toScheme) (P Q : E.pointsOver ℂ),
      (w ≫ C.ι) ≫ f = P.toMul.left → (w ≫ C.ι) ≫ g = Q.toMul.left →
      P.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O → Q.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O →
      (P+Q).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O → (P-Q).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O →
      let ψ := (Scheme.ΓSpecIso (.of ℂ)).hom.hom.comp (w ≫ p).appTop.hom
      ∃ (x y X' Y : ℂ) (a : (markedShort g₂ g₃).Nonsingular x y)
        (b : (markedShort g₂ g₃).Nonsingular X' Y),
        let Z := markedY (u (P+Q)) / 2
        u P = Point.some x y a ∧ u Q = Point.some X' Y b ∧
        x ≠ X' ∧ Z ≠ 0 ∧ -markedX (u (P+Q)) / Z ≠ 0 ∧ ψ A = x ∧ ψ B = y ∧
        ψ (h.appTop s) = -markedX (u (P+Q)) / Z ∧ ψ W = -1 / Z) :
    ∀ w : Z₀ ⟶ C.toScheme, actualUUUTest (A:=E) O f g (w ≫ C.ι) →
      (Scheme.ΓSpecIso (.of ℂ)).hom (w.appTop e.value) =
        -actualUUUSlope (A:=E) O f g u (w ≫ C.ι) +
        polarShift (U := U) (V := V) (.inr (p ≫ h)) (param ((w ≫ C.ι) ≫ sum))⁻¹ -
        polarShift e.first (param (((w ≫ C.ι) ≫ f) ≫ 𝟙 E.variety.left))⁻¹ -
        polarShift e.secondInput (param (((w ≫ C.ι) ≫ g) ≫ 𝟙 E.variety.left))⁻¹ := by
  apply polarLawUUVShared (g₂:=g₂) (g₃:=g₃) e p h sum hq s W A B
    (actualUUUTest (A:=E) O f g) (actualUUUSlope (A:=E) O f g u) param read law
  intro w ht
  obtain ⟨P,Q,hP,hQ,ho,hq',hr,hd⟩ := ht
  obtain ⟨x,y,X',Y,a,b,hx,hy,ne,hZ,hk,hA,hB,hs,hw⟩ :=
    points w P Q hP hQ ho hq' hr hd
  have add : u (P+Q) = Point.some x y a + Point.some X' Y b := by rw [map_add,hx,hy]
  rw [add] at hZ hk hs hw
  refine ⟨x,y,X',Y,a,b,ne,hZ,hk,hA,hB,hs,hw,?_⟩
  rw [actualUUUSlope_on (A:=E) O f g u _ ⟨P,Q,hP,hQ,ho,hq',hr,hd⟩ P Q hP hQ,hx,hy]
  simp only [markedX,markedY]
  ring

#print axioms polarLawUUVSharedPoints
end Q484.HeightFull.ActualVectorAtlas
