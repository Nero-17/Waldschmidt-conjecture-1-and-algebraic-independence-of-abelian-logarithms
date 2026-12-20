import Q484.HeightFull.ActualPolarLawByValues
import Q484.HeightFull.ActualAffineCoordinateDense
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection
namespace Q484.HeightFull.ActualVectorAtlas
set_option backward.isDefEq.respectTransparency false
attribute [local instance] sectionAlgebra
variable {S X D : Scheme.{0}} {U V : S.Opens}
variable {π : X ⟶ S} {f g : D ⟶ X} {B C : D.Opens}

theorem polarLawDenseValues {K : Type} [Field K] [Algebra K ℂ]
    (Y : Over (Spec (.of K))) [LocallyOfFiniteType Y.hom] [IsIntegral Y.left] (d : Γ((U ⊓ V : S.Opens).toScheme,⊤))
    (r : (U ⊓ V : S.Opens).toScheme ⟶ V.toScheme)
    (hr : r ≫ V.ι = (U ⊓ V : S.Opens).ι)
    (s : Γ(V.toScheme,⊤)) (hd : d * r.appTop s = 1)
    (c : Correction U V π f g B) (e : Correction U V π f g C)
    (a : Y.left ⟶ B.toScheme) (b : Y.left ⟶ C.toScheme)
    (p q : Input U V Y.left) (out : Γ(Y.left,⊤)) (ho : transition U V d p q out)
    (cut : Γ(Y.left,⊤)) (hn : cut ≠ 0)
    (values : ∀ w : Over.mk (fieldSpecMap K ℂ) ⟶ Y, ev w cut ≠ 0 → ∃ m i j k : ℂ,

    (∀ x : Y.left ⟶ V.toScheme, x ≫ V.ι = foot U V (restrictInput U V a c.first) → ev w (x.appTop s) = i) ∧
    (∀ x : Y.left ⟶ V.toScheme, x ≫ V.ι = foot U V (restrictInput U V a c.secondInput) → ev w (x.appTop s) = j) ∧
    (∀ x : Y.left ⟶ V.toScheme, x ≫ V.ι = foot U V p → ev w (x.appTop s) = k) ∧
    (ev w (a.appTop c.value) = -m + polarShift p k⁻¹ -
      polarShift (restrictInput U V a c.first) i⁻¹ - polarShift (restrictInput U V a c.secondInput) j⁻¹) ∧
    (ev w (b.appTop e.value) = -m + polarShift q k⁻¹ -
      polarShift (restrictInput U V b e.first) i⁻¹ - polarShift (restrictInput U V b e.secondInput) j⁻¹)) :
    Corrects d c e a b out := by
  let J := {w : Over.mk (fieldSpecMap K ℂ) ⟶ Y // ev w cut ≠ 0}
  refine polarLawByValues d r hr s hd c e a b p q out ho
    (fun w : J => (ev w.val).toRingHom) ?_ (fun w => values w.val w.property)
  intro x y eq
  exact actualAffineCoordinateDenseEv Y x y cut hn (fun w hw => eq ⟨w, hw⟩)

#print axioms polarLawDenseValues
end Q484.HeightFull.ActualVectorAtlas
