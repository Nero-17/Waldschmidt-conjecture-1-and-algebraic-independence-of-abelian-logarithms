import Q484.Crystal.ExceptionNeroSpecialN7Action

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 2600000
variable {L K : Type} [Field L] [Field K]
    (F : (Over (Spec (.of L)))ᵒᵖ ⥤ ModuleCat.{0} K)
    {A : Over (Spec (.of L))} [GrpObj A]

theorem specialN7Andre
    (split :
      (F.map (fst A A ≫ lift (𝟙 A) (1 : A ⟶ A)).op).hom +
      (F.map (snd A A ≫ lift (1 : A ⟶ A) (𝟙 A)).op).hom = LinearMap.id) :
    (F.map (MonObj.mul : A ⊗ A ⟶ A).op).hom =
      (F.map (fst A A).op).hom + (F.map (snd A A).op).hom := by
  have h₁ : lift (𝟙 A) (1 : A ⟶ A) ≫ MonObj.mul = 𝟙 A :=
    (CategoryTheory.Hom.mul_def (𝟙 A) (1 : A ⟶ A)).symm.trans (mul_one _)
  have h₂ : lift (1 : A ⟶ A) (𝟙 A) ≫ MonObj.mul = 𝟙 A :=
    (CategoryTheory.Hom.mul_def (1 : A ⟶ A) (𝟙 A)).symm.trans (one_mul _)
  have h := congrArg (fun f => LinearMap.comp f
    (F.map (MonObj.mul : A ⊗ A ⟶ A).op).hom) split
  simp only [LinearMap.add_comp, LinearMap.id_comp, ← ModuleCat.hom_comp,
    ← Functor.map_comp, ← op_comp, Category.assoc, h₁, h₂, Category.comp_id] at h
  exact h.symm

#print axioms specialN7Andre
end Q484.Crystal.NeroFirstCopy
