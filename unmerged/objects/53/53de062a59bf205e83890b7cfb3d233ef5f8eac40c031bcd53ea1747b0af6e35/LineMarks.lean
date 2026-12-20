import Q484.HeightFull.LineProduct
import Q484.Geometry.Points

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.Height
open Q484.Geometry

variable {S : Scheme.{0}} {X Z D Y : Over S} {I J : Type}
    (π : X ⟶ Z) (L : J → Over Z.left) (lp : ∀ j, Over.mk π.left ⟶ L j)
    (lf : IsLimit (Fan.mk (f := L) (Over.mk π.left) lp))

/-- Marked points in the punctured lines over the same base point, including
the case of an empty family. Evaluation of the inverse is componentwise. -/
noncomputable def lineProduct_marks (b : D ⟶ Z) :
    (∀ j, {u : D ⟶ lineFactor Z (L j) // u ≫ lineProjection Z (L j) = b}) ≃
      {R : schemePoints X D // R.toMul ≫ π = b} := by
  let h := fun u : ∀ j, {u : D ⟶ lineFactor Z (L j) // u ≫ lineProjection Z (L j) = b} =>
    lineProduct_lift π L lp lf b (fun j => (u j).val) (fun j => (u j).property)
  exact {
    toFun := fun u => ⟨Additive.ofMul (h u).choose,(h u).choose_spec.1⟩
    invFun := fun r j => ⟨r.val.toMul ≫ lineComponent π (lp j),by
      rw [Category.assoc,lineComponent_projection,r.property]⟩
    left_inv := fun u => funext fun j => Subtype.ext ((h u).choose_spec.2 j)
    right_inv := fun r => by
      apply Subtype.ext
      apply Additive.toMul.injective
      exact lineProduct_ext π L lp lf ((h _).choose_spec.1.trans r.property.symm)
        (h _).choose_spec.2
  }

theorem lineProduct_marks_read (b : D ⟶ Z)
    (r : {R : schemePoints X D // R.toMul ≫ π = b}) (j : J) :
    ((lineProduct_marks π L lp lf b).symm r j).val = r.val.toMul ≫ lineComponent π (lp j) := rfl

theorem lineProduct_marks_component (b : D ⟶ Z)
    (u : ∀ j, {u : D ⟶ lineFactor Z (L j) // u ≫ lineProjection Z (L j) = b}) (j : J) :
    (lineProduct_marks π L lp lf b u).val.toMul ≫ lineComponent π (lp j) = (u j).val := by
  rw [← lineProduct_marks_read,(lineProduct_marks π L lp lf b).symm_apply_apply]

variable (pr : I → (Z ⟶ Y)) (fan : IsLimit (Fan.mk (f := fun _ : I => Y) Z pr))

include lf fan in
theorem lineProduct_vector (a : I → schemePoints Y D)
    (u : ∀ j, D ⟶ lineFactor Z (L j))
    (hu : ∀ j i, u j ≫ lineProjection Z (L j) ≫ pr i = (a i).toMul) :
    ∃! R : schemePoints X D, (∀ i, R.toMul ≫ π ≫ pr i = (a i).toMul) ∧
      ∀ j, R.toMul ≫ lineComponent π (lp j) = u j := by
  let b := Fan.IsLimit.lift fan (fun i => (a i).toMul)
  have hb (i : I) : b ≫ pr i = (a i).toMul := Fan.IsLimit.fac fan (fun j => (a j).toMul) i
  have hu' (j : J) : u j ≫ lineProjection Z (L j) = b := by
    apply fan.hom_ext
    rintro ⟨i⟩
    exact (Category.assoc _ _ _).trans ((hu j i).trans (hb i).symm)
  obtain ⟨r,hr,hru⟩ := lineProduct_lift π L lp lf b u hu'
  refine ⟨Additive.ofMul r,⟨fun i => ?_,hru⟩,?_⟩
  · change r ≫ π ≫ pr i = _
    rw [← Category.assoc,hr,hb]
  · intro R hR
    apply Additive.toMul.injective
    apply lineProduct_ext π L lp lf _ (fun j => (hR.2 j).trans (hru j).symm)
    change R.toMul ≫ π = r ≫ π
    rw [hr]
    apply fan.hom_ext
    rintro ⟨i⟩
    exact (Category.assoc _ _ _).trans ((hR.1 i).trans (hb i).symm)

end Q484.Height

