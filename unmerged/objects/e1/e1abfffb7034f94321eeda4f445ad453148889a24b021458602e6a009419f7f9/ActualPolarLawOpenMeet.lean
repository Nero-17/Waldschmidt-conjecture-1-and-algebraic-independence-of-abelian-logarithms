import Q484.HeightFull.ActualPolarLawOpenValues
import Q484.HeightFull.ActualPolarLawMeet
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection
namespace Q484.HeightFull.ActualVectorAtlas
set_option backward.isDefEq.respectTransparency false
attribute [local instance] sectionAlgebra
variable {S X D : Scheme.{0}} {U V : S.Opens}
variable {π : X ⟶ S} {f g : D ⟶ X} {B C : D.Opens}

set_option maxHeartbeats 2200000
local notation "M₀" => (B ⊓ C : D.Opens)
theorem polarLawOpenMeet {K : Type} [Field K] [Algebra K ℂ]
    (base : (M₀).toScheme ⟶ Spec (.of K)) [IsReduced (Over.mk base).left] (d : Γ((U ⊓ V : S.Opens).toScheme,⊤))
    (r : (U ⊓ V : S.Opens).toScheme ⟶ V.toScheme)
    (hr : r ≫ V.ι = (U ⊓ V : S.Opens).ι)
    (s : Γ(V.toScheme,⊤)) (hd : d * r.appTop s = 1)
    (c : Correction U V π f g B) (e : Correction U V π f g C)
    (a : (M₀).toScheme ⟶ B.toScheme) (b : (M₀).toScheme ⟶ C.toScheme)
    (p q : Input U V (M₀).toScheme) (same : foot U V p = foot U V q)
    (ha : a ≫ B.ι = (M₀).ι) (hb : b ≫ C.ι = (M₀).ι)
    (test : (Over.mk (fieldSpecMap K ℂ) ⟶ Over.mk base) → Prop) (hn : ComplexTest test)
    (values : ∀ w : Over.mk (fieldSpecMap K ℂ) ⟶ Over.mk base, test w → ∃ m i j k : ℂ,

    (∀ x : (M₀).toScheme ⟶ V.toScheme, x ≫ V.ι = foot U V (restrictInput U V a c.first) → ev w (x.appTop s) = i) ∧
    (∀ x : (M₀).toScheme ⟶ V.toScheme, x ≫ V.ι = foot U V (restrictInput U V a c.secondInput) → ev w (x.appTop s) = j) ∧
    (∀ x : (M₀).toScheme ⟶ V.toScheme, x ≫ V.ι = foot U V p → ev w (x.appTop s) = k) ∧
    (ev w (a.appTop c.value) = -m + polarShift p k⁻¹ -
      polarShift (restrictInput U V a c.first) i⁻¹ - polarShift (restrictInput U V a c.secondInput) j⁻¹) ∧
    (ev w (b.appTop e.value) = -m + polarShift q k⁻¹ -
      polarShift (restrictInput U V b e.first) i⁻¹ - polarShift (restrictInput U V b e.secondInput) j⁻¹)) :
    ∀ {T : Scheme.{0}} (A : T ⟶ B.toScheme) (E : T ⟶ C.toScheme),
      A ≫ B.ι = E ≫ C.ι → ∀ t : Γ(T,⊤),
      (∀ x : T ⟶ (M₀).toScheme, x ≫ a = A → x ≫ b = E →
        transition U V d (restrictInput U V x p) (restrictInput U V x q) t) →
      Corrects d c e A E t := by
  obtain ⟨z,hz⟩ := polarTransitionExists d p q same
  have hc := polarLawOpenValues (Over.mk base) d r hr s hd c e a b p q z hz test hn values
  intro T A E h t ht
  exact polarCorrectsMeet a b ha hb hz hc A E h t ht

#print axioms polarLawOpenMeet
end Q484.HeightFull.ActualVectorAtlas

