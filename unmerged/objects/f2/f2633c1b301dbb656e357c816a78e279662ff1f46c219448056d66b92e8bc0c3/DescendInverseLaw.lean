import Mathlib

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SemiCartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Q484.HeightFull

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category C] [Category D]
  [CartesianMonoidalCategory C] [CartesianMonoidalCategory D]
  [BraidedCategory C] [BraidedCategory D]

/-- Reflection of the two inverse identities only requires injectivity on endomorphisms. -/
theorem descendInverseLaw (F : C ⥤ D) [F.Monoidal]
    {X : C} {Y : D} [GrpObj Y] (t : Y ≅ F.obj X)
    (inj : Function.Injective (F.map : (X ⟶ X) → _))
    (m : X ⊗ X ⟶ X) (i : X ⟶ X) (e : 𝟙_ C ⟶ X)
    (hm : (t.hom ⊗ₘ t.hom) ≫ Functor.LaxMonoidal.μ F X X ≫ F.map m = μ[Y] ≫ t.hom)
    (hi : t.hom ≫ F.map i = ι[Y] ≫ t.hom)
    (he : Functor.LaxMonoidal.ε F ≫ F.map e = η[Y] ≫ t.hom) :
    (lift i (𝟙 X) ≫ m = toUnit X ≫ e) ∧ (lift (𝟙 X) i ≫ m = toUnit X ≫ e) := by
  let j (a : X ⟶ X) := F.map a ≫ t.inv
  have hj : Function.Injective j := fun _ _ h => inj ((cancel_mono t.inv).mp h)
  have jm (a b : X ⟶ X) : j (lift a b ≫ m) = j a * j b := by
    apply (cancel_mono t.hom).mp
    rw [CategoryTheory.Hom.mul_def, Category.assoc, Category.assoc, ← hm, lift_map_assoc]
    simp only [j, Category.assoc, Iso.inv_hom_id, Category.comp_id, Functor.map_comp,
      Functor.Monoidal.lift_μ_assoc]
  have je : j (toUnit X ≫ e) = 1 := by
    apply (cancel_mono t.hom).mp
    rw [CategoryTheory.Hom.one_def, Category.assoc, Category.assoc, ← he]
    simp only [j, Iso.inv_hom_id, Category.comp_id, Functor.map_comp,
      Functor.Monoidal.toUnit_ε_assoc]
  have ji : j i = (j (𝟙 X))⁻¹ := by
    change j i = j (𝟙 X) ≫ ι[Y]
    apply (cancel_mono t.hom).mp
    rw [Category.assoc, Category.assoc, ← hi]
    simp [j]
  constructor
  · apply hj
    rw [jm, ji, je, inv_mul_cancel]
  · apply hj
    rw [jm, ji, je, mul_inv_cancel]

#print axioms descendInverseLaw
end Q484.HeightFull
