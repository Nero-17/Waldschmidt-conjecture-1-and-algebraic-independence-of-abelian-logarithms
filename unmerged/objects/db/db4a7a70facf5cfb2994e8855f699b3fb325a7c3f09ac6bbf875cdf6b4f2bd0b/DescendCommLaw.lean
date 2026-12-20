import Mathlib

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SemiCartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Q484.HeightFull
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

/-- Only the comparison on the binary product must reflect equality. -/
theorem descendCommLaw {C D : Type*} [Category C] [Category D]
    [CartesianMonoidalCategory C] [CartesianMonoidalCategory D]
    [BraidedCategory C] [BraidedCategory D]
    (F : C ⥤ D) [F.Monoidal] {X : C} {Y : D} [GrpObj Y] [IsCommMonObj Y] (t : Y ≅ F.obj X)
    (inj : Function.Injective (F.map : (X ⊗ X ⟶ X) → _))
    (m : X ⊗ X ⟶ X)
    (hm : (t.hom ⊗ₘ t.hom) ≫ Functor.LaxMonoidal.μ F X X ≫ F.map m = μ[Y] ≫ t.hom) :
    (β_ X X).hom ≫ m = m := by
  let j (a : X ⊗ X ⟶ X) := F.map a ≫ t.inv
  have hj : Function.Injective j :=
    fun _ _ h => inj ((cancel_mono t.inv).mp h)
  have jm (a b : X ⊗ X ⟶ X) : j (lift a b ≫ m) = j a * j b := by
    apply (cancel_mono t.hom).mp
    rw [CategoryTheory.Hom.mul_def, Category.assoc, Category.assoc, ← hm, lift_map_assoc]
    simp only [j, Category.assoc, Iso.inv_hom_id, Category.comp_id, Functor.map_comp,
      Functor.Monoidal.lift_μ_assoc]
  apply hj
  rw [← lift_snd_fst, jm, mul_comm, ← jm, lift_fst_snd, Category.id_comp]

#print axioms descendCommLaw
end Q484.HeightFull
