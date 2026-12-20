import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.Height

variable {S : Scheme.{0}} {X Z : Over S} {J : Type}

abbrev lineFactor (Z : Over S) (L : Over Z.left) : Over S :=
  Over.mk (L.hom ≫ Z.hom)

def lineProjection (Z : Over S) (L : Over Z.left) : lineFactor Z L ⟶ Z :=
  Over.homMk L.hom rfl

def lineComponent (π : X ⟶ Z) {L : Over Z.left} (p : Over.mk π.left ⟶ L) :
    X ⟶ lineFactor Z L :=
  Over.homMk p.left (by
    change p.left ≫ L.hom ≫ Z.hom = X.hom
    rw [← Category.assoc,Over.w p]
    exact Over.w π)

theorem lineComponent_projection (π : X ⟶ Z) {L : Over Z.left} (p : Over.mk π.left ⟶ L) :
    lineComponent π p ≫ lineProjection Z L = π :=
  Over.OverMorphism.ext (Over.w p)

variable (π : X ⟶ Z) (L : J → Over Z.left) (lp : ∀ j, Over.mk π.left ⟶ L j)
    (lf : IsLimit (Fan.mk (f := L) (Over.mk π.left) lp)) {D : Over S}

include lf in
theorem lineProduct_lift (b : D ⟶ Z) (u : ∀ j, D ⟶ lineFactor Z (L j))
    (hu : ∀ j, u j ≫ lineProjection Z (L j) = b) :
    ∃ z : D ⟶ X, z ≫ π = b ∧ ∀ j, z ≫ lineComponent π (lp j) = u j := by
  let v (j : J) : Over.mk b.left ⟶ L j := Over.homMk (u j).left
    (congrArg (fun m : D ⟶ Z => m.left) (hu j))
  let t := Fan.IsLimit.lift lf v
  have ht : t.left ≫ π.left = b.left := Over.w t
  let z : D ⟶ X := Over.homMk t.left (by
    rw [← Over.w π,← Category.assoc,ht,Over.w b])
  refine ⟨z,Over.OverMorphism.ext ht,fun j => Over.OverMorphism.ext ?_⟩
  exact congrArg (fun m : Over.mk b.left ⟶ L j => m.left) (Fan.IsLimit.fac lf v j)

include lf in
theorem lineProduct_ext {x y : D ⟶ X} (hb : x ≫ π = y ≫ π)
    (h : ∀ j, x ≫ lineComponent π (lp j) = y ≫ lineComponent π (lp j)) : x = y := by
  let u : Over.mk (x.left ≫ π.left) ⟶ Over.mk π.left := Over.homMk x.left rfl
  let v : Over.mk (x.left ≫ π.left) ⟶ Over.mk π.left := Over.homMk y.left
    (congrArg (fun m : D ⟶ Z => m.left) hb.symm)
  have he : u = v := by
    apply lf.hom_ext
    rintro ⟨j⟩
    apply Over.OverMorphism.ext
    exact congrArg (fun m : D ⟶ lineFactor Z (L j) => m.left) (h j)
  exact Over.OverMorphism.ext (congrArg
    (fun m : Over.mk (x.left ≫ π.left) ⟶ Over.mk π.left => m.left) he)

end Q484.Height
