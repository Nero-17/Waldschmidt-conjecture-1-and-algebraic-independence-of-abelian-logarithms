import Mathlib

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Q484.HeightFull
set_option maxHeartbeats 1200000

theorem descendUnitLaw {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
    {X : C} {Y : D} [MonObj Y] (t : Y ≅ F.obj X)
    (m : X ⊗ X ⟶ X) (e : 𝟙_ C ⟶ X)
    (hm : (t.hom ⊗ₘ t.hom) ≫ Functor.LaxMonoidal.μ F X X ≫ F.map m = μ[Y] ≫ t.hom)
    (he : ε F ≫ F.map e = η[Y] ≫ t.hom)
    (injL : Function.Injective (F.map : (𝟙_ C ⊗ X ⟶ X) → _))
    (injR : Function.Injective (F.map : (X ⊗ 𝟙_ C ⟶ X) → _)) :
    (e ▷ X) ≫ m = (λ_ X).hom ∧ (X ◁ e) ≫ m = (ρ_ X).hom := by
  constructor
  · apply injL
    apply (cancel_epi (Functor.LaxMonoidal.μ F (𝟙_ C) X)).mp
    apply (cancel_epi (ε F ⊗ₘ t.hom)).mp
    rw [F.map_comp, ← μ_natural_left_assoc, ← tensorUnit_whiskerLeft_comp_leftUnitor_hom,
      ← tensorHom_id, ← Category.assoc, tensorHom_comp_tensorHom, he, Category.comp_id]
    have h : ((η[Y] ≫ t.hom) ⊗ₘ t.hom) = (η[Y] ▷ Y) ≫ (t.hom ⊗ₘ t.hom) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
    rw [h, Category.assoc, hm, ← Category.assoc, MonObj.one_mul, leftUnitor_naturality]
  · apply injR
    apply (cancel_epi (Functor.LaxMonoidal.μ F X (𝟙_ C))).mp
    apply (cancel_epi (t.hom ⊗ₘ ε F)).mp
    rw [F.map_comp, ← μ_natural_right_assoc, ← whiskerRight_tensorUnit_comp_rightUnitor_hom,
      ← id_tensorHom, ← Category.assoc, tensorHom_comp_tensorHom, he, Category.comp_id]
    have h : (t.hom ⊗ₘ (η[Y] ≫ t.hom)) = (Y ◁ η[Y]) ≫ (t.hom ⊗ₘ t.hom) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
    rw [h, Category.assoc, hm, ← Category.assoc, MonObj.mul_one, rightUnitor_naturality]

#print axioms descendUnitLaw
end Q484.HeightFull
