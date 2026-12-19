import Q484.Crystal.ExceptionNeroSpecialN7Action
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 2200000
variable {L K : Type} [Field L] [Field K]
    (F : (Over (Spec (.of L)))ᵒᵖ ⥤ ModuleCat.{0} K)
    {A : Over (Spec (.of L))} [GrpObj A]

theorem specialN7Axes
    (constant : (F.map (1 : A ⟶ A).op).hom = 0)
    (axes : ∀ u v : F.obj (Opposite.op (A ⊗ A)),
      (F.map (lift (𝟙 A) (1 : A ⟶ A)).op).hom u =
      (F.map (lift (𝟙 A) (1 : A ⟶ A)).op).hom v →
      (F.map (lift (1 : A ⟶ A) (𝟙 A)).op).hom u =
      (F.map (lift (1 : A ⟶ A) (𝟙 A)).op).hom v → u = v) :
    (F.map (MonObj.mul : A ⊗ A ⟶ A).op).hom =
      (F.map (fst A A).op).hom + (F.map (snd A A).op).hom := by
  have h (a b : A ⟶ A) : lift a b ≫ MonObj.mul = a * b :=
    (CategoryTheory.Hom.mul_def a b).symm
  have h₁ : lift (𝟙 A) (1 : A ⟶ A) ≫ MonObj.mul = 𝟙 A :=
    (h _ _).trans (mul_one _)
  have h₂ : lift (1 : A ⟶ A) (𝟙 A) ≫ MonObj.mul = 𝟙 A :=
    (h _ _).trans (one_mul _)
  apply LinearMap.ext
  intro w
  apply axes <;>
    simp only [LinearMap.add_apply, map_add, ← LinearMap.comp_apply,
      ← ModuleCat.hom_comp, ← Functor.map_comp, ← op_comp, h₁, h₂, lift_fst, lift_snd,
      mul_one, one_mul, constant, LinearMap.zero_apply, zero_add, add_zero]

#print axioms specialN7Axes
end Q484.Crystal.NeroFirstCopy
