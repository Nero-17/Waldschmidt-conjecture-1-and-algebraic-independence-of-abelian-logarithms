import Mathlib

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SemiCartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Q484.HeightFull
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

/-- Only the comparison on the triple product must reflect equality. -/
theorem descendAssocLaw {C D : Type*} [Category C] [Category D]
    [CartesianMonoidalCategory C] [CartesianMonoidalCategory D]
    [BraidedCategory C] [BraidedCategory D]
    (F : C ⥤ D) [F.Monoidal] {X : C} {Y : D} [GrpObj Y] (t : Y ≅ F.obj X)
    (inj : Function.Injective (F.map : ((X ⊗ X) ⊗ X ⟶ X) → _))
    (m : X ⊗ X ⟶ X)
    (hm : (t.hom ⊗ₘ t.hom) ≫ Functor.LaxMonoidal.μ F X X ≫ F.map m = μ[Y] ≫ t.hom) :
    (m ▷ X) ≫ m = (α_ X X X).hom ≫ (X ◁ m) ≫ m := by
  let j (a : (X ⊗ X) ⊗ X ⟶ X) := F.map a ≫ t.inv
  have hj : Function.Injective j :=
    fun _ _ h => inj ((cancel_mono t.inv).mp h)
  have jm (a b : (X ⊗ X) ⊗ X ⟶ X) : j (lift a b ≫ m) = j a * j b := by
    apply (cancel_mono t.hom).mp
    rw [CategoryTheory.Hom.mul_def, Category.assoc, Category.assoc, ← hm, lift_map_assoc]
    simp only [j, Category.assoc, Iso.inv_hom_id, Category.comp_id, Functor.map_comp,
      Functor.Monoidal.lift_μ_assoc]
  have jp (a : (X ⊗ X) ⊗ X ⟶ X ⊗ X) :
      j (a ≫ m) = j (a ≫ fst _ _) * j (a ≫ snd _ _) := by
    rw [← jm, lift_comp_fst_snd]
  apply hj
  rw [← Category.assoc, jp, whiskerRight_fst, whiskerRight_snd, jp, jp,
    Category.assoc, whiskerLeft_fst, Category.assoc, whiskerLeft_snd,
    associator_hom_fst, ← Category.assoc, jp, Category.assoc, Category.assoc,
    associator_hom_snd_fst, associator_hom_snd_snd, mul_assoc]

#print axioms descendAssocLaw
end Q484.HeightFull
