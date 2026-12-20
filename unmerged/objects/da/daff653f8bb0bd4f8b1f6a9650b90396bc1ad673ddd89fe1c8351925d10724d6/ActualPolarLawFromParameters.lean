import Q484.HeightFull.ActualPolarLawReads
open CategoryTheory AlgebraicGeometry
namespace Q484.HeightFull.ActualVectorAtlas
set_option backward.isDefEq.respectTransparency false
variable {S X D T : Scheme.{0}} {U V : S.Opens} {R : Type} [Field R]
variable {π : X ⟶ S} {f g : D ⟶ X} {B C : D.Opens}

theorem polarLawFromParameters (d : Γ((U ⊓ V : S.Opens).toScheme,⊤))
    (r : (U ⊓ V : S.Opens).toScheme ⟶ V.toScheme)
    (hr : r ≫ V.ι = (U ⊓ V : S.Opens).ι)
    (s : Γ(V.toScheme,⊤)) (hd : d * r.appTop s = 1)
    (c : Correction U V π f g B) (e : Correction U V π f g C)
    (a : T ⟶ B.toScheme) (b : T ⟶ C.toScheme)
    (p q : Input U V T) (out : Γ(T,⊤)) (ho : transition U V d p q out)
    (φ : Γ(T,⊤) →+* R) (inj : Function.Injective φ)
    (m i j k : R)
    (hi : ∀ x : T ⟶ V.toScheme, x ≫ V.ι = foot U V (restrictInput U V a c.first) → φ (x.appTop s) = i)
    (hj : ∀ x : T ⟶ V.toScheme, x ≫ V.ι = foot U V (restrictInput U V a c.secondInput) → φ (x.appTop s) = j)
    (hk : ∀ x : T ⟶ V.toScheme, x ≫ V.ι = foot U V p → φ (x.appTop s) = k)
    (hc : φ (a.appTop c.value) = -m + polarShift p k⁻¹ -
      polarShift (restrictInput U V a c.first) i⁻¹ - polarShift (restrictInput U V a c.secondInput) j⁻¹)
    (he : φ (b.appTop e.value) = -m + polarShift q k⁻¹ -
      polarShift (restrictInput U V b e.first) i⁻¹ - polarShift (restrictInput U V b e.secondInput) j⁻¹) :
    Corrects d c e a b out := by
  exact polarLawCorrects d c e a b p q out ho φ inj m i⁻¹ j⁻¹ k⁻¹
    (polarReadsInverse r hr d s hd φ _ i hi)
    (polarReadsInverse r hr d s hd φ _ j hj)
    (polarReadsInverse r hr d s hd φ _ k hk) hc he

#print axioms polarLawFromParameters
end Q484.HeightFull.ActualVectorAtlas
