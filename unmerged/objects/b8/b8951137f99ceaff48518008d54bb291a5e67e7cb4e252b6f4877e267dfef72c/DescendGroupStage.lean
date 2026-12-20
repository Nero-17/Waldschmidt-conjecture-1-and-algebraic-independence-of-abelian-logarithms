import Mathlib

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SemiCartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Q484.HeightFull
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- The finite diagram of the group law and the two comparison squares at the generic fibre. -/
theorem descendGroupStage {S T : AlgebraicGeometry.Scheme.{0}} (f : T ⟶ S)
    {X : Over S} {Y : Over T} [GrpObj Y] (t : Y ≅ (Over.pullback f).obj X)
    (m : X ⊗ X ⟶ X) (i : X ⟶ X) (e : 𝟙_ (Over S) ⟶ X)
    (hl : (e ▷ X) ≫ m = (λ_ X).hom)
    (hr : (X ◁ e) ≫ m = (ρ_ X).hom)
    (ha : (m ▷ X) ≫ m = (α_ X X X).hom ≫ (X ◁ m) ≫ m)
    (hli : lift i (𝟙 X) ≫ m = toUnit X ≫ e)
    (hri : lift (𝟙 X) i ≫ m = toUnit X ≫ e)
    (hc : (β_ X X).hom ≫ m = m)
    (hm : (t.hom ⊗ₘ t.hom) ≫ Functor.LaxMonoidal.μ (Over.pullback f) X X ≫
      (Over.pullback f).map m = μ[Y] ≫ t.hom)
    (he : Functor.LaxMonoidal.ε (Over.pullback f) ≫ (Over.pullback f).map e = η[Y] ≫ t.hom) :
    ∃ (_ : GrpObj X) (_ : IsCommMonObj X), IsMonHom t.hom ∧ μ[X] = m ∧ ι[X] = i ∧ η[X] = e := by
  letI : GrpObj X := {
    one := e
    mul := m
    inv := i
    one_mul := hl
    mul_one := hr
    mul_assoc := ha
    left_inv := hli
    right_inv := hri }
  refine ⟨inferInstance, ⟨hc⟩, ?_, rfl, rfl, rfl⟩
  constructor
  · exact he.symm
  · exact hm.symm

#print axioms descendGroupStage
end Q484.HeightFull
