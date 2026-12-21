import Q484.Crystal.ExceptionNeroSpecialN7PointExt

open CategoryTheory MonoidalCategory AlgebraicGeometry
namespace Q484.Crystal.NeroFirstCopy
variable {L : Type} [Field L] [IsAlgClosed L]
local notation "U" => 𝟙_ (Over (Spec (CommRingCat.of L)))
variable {S X Y : Over (Spec (.of L))} {A B : Type}

theorem specialN7PointMark (m : S ≅ X) (phi : X ≅ Y)
    (xpt : (U ⟶ X) → A) (ypt : (U ⟶ Y) → B) (pick : A → B)
    (hphi : ∀ P, ypt (P ≫ phi.hom) = pick (xpt P))
    (r : B → B) (f : S ⟶ Y) :
    (∀ P : U ⟶ S, ypt (P ≫ f) = r (ypt (P ≫ (m.trans phi).hom))) ↔
    (∀ P : U ⟶ S, ypt (P ≫ f) = r (pick (xpt (P ≫ m.hom)))) := by
  have h (P : U ⟶ S) : ypt (P ≫ (m.trans phi).hom) = pick (xpt (P ≫ m.hom)) := by
    change ypt (P ≫ m.hom ≫ phi.hom) = _
    rw [← Category.assoc, hphi]
  simp only [h]

theorem specialN7PointMark_unique [AlgebraicGeometry.IsReduced X.left]
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom] [IsSeparated Y.hom]
    (phi psi : X ≅ Y) (ypt : (U ⟶ Y) → B) (inj : Function.Injective ypt)
    (h : ∀ P : U ⟶ X, ypt (P ≫ phi.hom) = ypt (P ≫ psi.hom)) : phi = psi := by
  apply CategoryTheory.Iso.ext
  exact specialN7PointExt phi.hom psi.hom (fun P => inj (h P))

#print axioms specialN7PointMark
#print axioms specialN7PointMark_unique
end Q484.Crystal.NeroFirstCopy
