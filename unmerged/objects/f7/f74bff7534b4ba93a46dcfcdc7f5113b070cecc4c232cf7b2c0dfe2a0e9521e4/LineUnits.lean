import Q484.HeightFull.LineProduct
import Q484.Geometry.Points

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.Geometry

variable {S : Scheme.{0}} {X Z T D : Over S} {J : Type} {M : J → Over S}
  {A : Type*} [AddCommGroup A]
  [GrpObj X] [GrpObj Z]

theorem lineProduct_units (π : X ⟶ Z) [IsMonHom π] (L : J → Over Z.left)
    (lp : ∀ j, Over.mk π.left ⟶ L j)
    (lf : IsLimit (Fan.mk (f := L) (Over.mk π.left) lp))
    [∀ j, GrpObj (lineFactor Z (L j))] [∀ j, IsMonHom (lineComponent π (lp j))]
    (c : T ⟶ X) (t : T ⟶ Over.mk (𝟙 S)) (sq : IsPullback c t π 1)
    (tp : ∀ j, T ⟶ M j) (incl : ∀ j, M j ⟶ lineFactor Z (L j))
    (hpr : ∀ j, c ≫ lineComponent π (lp j) = tp j ≫ incl j)
    (u : (J → A) → (D ⟶ T)) (u₁ : ∀ j, A → (D ⟶ M j))
    (hu : ∀ z j, u z ≫ tp j = u₁ j (z j))
    (mul : ∀ j a b, u₁ j (a+b) ≫ incl j = (u₁ j a ≫ incl j) * (u₁ j b ≫ incl j)) :
    ∃ torusO : (J → A) →+ schemePoints X D, ∀ z, (torusO z).toMul = u z ≫ c := by
  refine ⟨AddMonoidHom.mk' (fun z => Additive.ofMul (u z ≫ c)) ?_, fun _ => rfl⟩
  intro z w
  apply Additive.toMul.injective
  change u (z+w) ≫ c = (u z ≫ c) * (u w ≫ c)
  apply lineProduct_ext π L lp lf
  · simp [MonObj.mul_comp, sq.w]
  · intro j
    simp only [MonObj.mul_comp, Category.assoc, hpr]
    rw [← Category.assoc, ← Category.assoc (u z), ← Category.assoc (u w), hu, hu, hu]
    exact mul j (z j) (w j)

end Q484.Height
