import Q484.HeightFull.ActionRankPi
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
set_option backward.isDefEq.respectTransparency false

theorem actionRankMap {I : Type} [Finite I] {T : Scheme.{0}}
    {G Y : Over T} [GrpObj G] [GrpObj Y]
    [GrpObj (∏ᶜ fun _ : I => Y)] [∀ i, IsMonHom (Pi.π (fun _ : I => Y) i)]
    (π : G ⟶ (∏ᶜ fun _ : I => Y))
    [∀ i, IsMonHom (π ≫ Pi.π (fun _ : I => Y) i)] : IsMonHom π := by
  constructor
  · apply Pi.hom_ext
    intro i
    rw [Category.assoc,MonObj.one_eq_one,MonObj.one_eq_one,MonObj.one_comp,MonObj.one_comp]
  · apply Pi.hom_ext
    intro i
    rw [Category.assoc,MonObj.mul_eq_mul,MonObj.mul_comp,
      MonObj.mul_eq_mul, MonObj.comp_mul,MonObj.mul_comp]
    simp

#print axioms actionRankMap
end Q484.HeightFull
