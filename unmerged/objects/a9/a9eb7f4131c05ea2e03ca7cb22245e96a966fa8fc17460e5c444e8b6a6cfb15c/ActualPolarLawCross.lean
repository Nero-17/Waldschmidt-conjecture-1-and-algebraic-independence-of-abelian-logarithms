import Q484.HeightFull.ActualPolarLawMeet
open CategoryTheory AlgebraicGeometry
namespace Q484.HeightFull.ActualVectorAtlas
set_option backward.isDefEq.respectTransparency false
variable {S X D T : Scheme.{0}} {U V : S.Opens}
    {d : Γ((U ⊓ V : S.Opens).toScheme,⊤)}
    {π : X ⟶ S} {f g : D ⟶ X} {B C : D.Opens}
    {c : Correction U V π f g B} {e : Correction U V π f g C}
local notation "M₀" => (B ⊓ C : D.Opens)

theorem polarCorrectsCross (l : (M₀).toScheme ⟶ B.toScheme)
    (r : (M₀).toScheme ⟶ C.toScheme)
    (hl : l ≫ B.ι = (M₀).ι) (hr : r ≫ C.ι = (M₀).ι)
    (p : B.toScheme ⟶ U.toScheme) (q : C.toScheme ⟶ V.toScheme)
    (h : (l ≫ p) ≫ U.ι = (r ≫ q) ≫ V.ι)
    (check : ∀ z, transition U V d (.inl (l ≫ p)) (.inr (r ≫ q)) z →
      Corrects d c e l r z)
    (a : T ⟶ B.toScheme) (b : T ⟶ C.toScheme) (eq : a ≫ B.ι = b ≫ C.ι)
    (x : T ⟶ (U ⊓ V : S.Opens).toScheme)
    (hx : x ≫ (U ⊓ V : S.Opens).ι = (a ≫ p) ≫ U.ι) :
    Corrects d c e a b (x.appTop d) := by
  obtain ⟨z,hz⟩ := polarTransitionExists d (.inl (l ≫ p)) (.inr (r ≫ q)) h
  apply polarCorrectsMeet l r hl hr hz (check z hz) a b eq
  intro y hy _
  refine ⟨x, ?_, ?_, rfl⟩
  · rw [hx, ← hy, Category.assoc y l p]
  · rw [hx, ← hy, Category.assoc y l p, Category.assoc, h, Category.assoc, Category.assoc y, Category.assoc r]

theorem polarCorrectsSame (l : (M₀).toScheme ⟶ B.toScheme)
    (r : (M₀).toScheme ⟶ C.toScheme)
    (hl : l ≫ B.ι = (M₀).ι) (hr : r ≫ C.ι = (M₀).ι)
    (hc : Corrects d c e l r 0)
    (a : T ⟶ B.toScheme) (b : T ⟶ C.toScheme) (eq : a ≫ B.ι = b ≫ C.ι) :
    Corrects d c e a b 0 := by
  let p := restrictInput U V l c.first
  have hz : transition U V d p p 0 := by cases p <;> rfl
  apply polarCorrectsMeet l r hl hr hz hc a b eq
  intro y _ _
  cases p <;> rfl

#print axioms polarCorrectsCross
#print axioms polarCorrectsSame
end Q484.HeightFull.ActualVectorAtlas


