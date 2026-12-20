import Q484.HeightFull.ActualPolarLawFromParameters
open CategoryTheory AlgebraicGeometry
namespace Q484.HeightFull.ActualVectorAtlas
set_option backward.isDefEq.respectTransparency false
variable {S X D T : Scheme.{0}} {U V : S.Opens} {R : Type} [Field R]
variable {π : X ⟶ S} {f g : D ⟶ X} {B C : D.Opens}

theorem polarLawByValues (d : Γ((U ⊓ V : S.Opens).toScheme,⊤))
    (r : (U ⊓ V : S.Opens).toScheme ⟶ V.toScheme)
    (hr : r ≫ V.ι = (U ⊓ V : S.Opens).ι)
    (s : Γ(V.toScheme,⊤)) (hd : d * r.appTop s = 1)
    (c : Correction U V π f g B) (e : Correction U V π f g C)
    (a : T ⟶ B.toScheme) (b : T ⟶ C.toScheme)
    (p q : Input U V T) (out : Γ(T,⊤)) (ho : transition U V d p q out)
    {J : Type} (ev : J → Γ(T,⊤) →+* R)
    (sep : ∀ x y, (∀ w, ev w x = ev w y) → x = y)
    (values : ∀ w, ∃ m i j k : R,

    (∀ x : T ⟶ V.toScheme, x ≫ V.ι = foot U V (restrictInput U V a c.first) → ev w (x.appTop s) = i) ∧
    (∀ x : T ⟶ V.toScheme, x ≫ V.ι = foot U V (restrictInput U V a c.secondInput) → ev w (x.appTop s) = j) ∧
    (∀ x : T ⟶ V.toScheme, x ≫ V.ι = foot U V p → ev w (x.appTop s) = k) ∧
    (ev w (a.appTop c.value) = -m + polarShift p k⁻¹ -
      polarShift (restrictInput U V a c.first) i⁻¹ - polarShift (restrictInput U V a c.secondInput) j⁻¹) ∧
    (ev w (b.appTop e.value) = -m + polarShift q k⁻¹ -
      polarShift (restrictInput U V b e.first) i⁻¹ - polarShift (restrictInput U V b e.secondInput) j⁻¹)) :
    Corrects d c e a b out := by
  intro u v hu hv
  apply sep
  intro w
  obtain ⟨m,i,j,k,hi,hj,hk,hc,he⟩ := values w
  have fi := polarReadsInverse r hr d s hd (ev w) (restrictInput U V a c.first) i hi
  have fj := polarReadsInverse r hr d s hd (ev w) (restrictInput U V a c.secondInput) j hj
  have fk := polarReadsInverse r hr d s hd (ev w) p k hk
  simp only [map_sub, hc, he, polarShiftDelta d (ev w) _ _ _ fi u hu,
    polarShiftDelta d (ev w) _ _ _ fj v hv, polarShiftDelta d (ev w) _ _ _ fk out ho]
  abel

#print axioms polarLawByValues
end Q484.HeightFull.ActualVectorAtlas
