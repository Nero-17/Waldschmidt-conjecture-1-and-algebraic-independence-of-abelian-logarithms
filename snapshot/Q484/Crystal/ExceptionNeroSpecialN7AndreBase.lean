import Q484.Crystal.ExceptionNeroSpecialN7Andre
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 2600000
variable {L K : Type} [Field L] [Field K]
    (F : (Over (Spec (.of L)))ᵒᵖ ⥤ ModuleCat.{0} K)
    {A : Over (Spec (.of L))} [GrpObj A]

theorem specialN7AndreBase {B D U : Type} [Field B] [Algebra B K]
    [Ring D] [AddCommGroup U] [Module B U]
    (rho : Dᵐᵒᵖ →+* Module.End B U) (e₁ e₂ : D) (sum : e₁ + e₂ = 1)
    (base : F.obj (Opposite.op (A ⊗ A)) ≃ₗ[K] (K ⊗[B] U))
    (first : ∀ v, base ((F.map (fst A A ≫ lift (𝟙 A) (1 : A ⟶ A)).op).hom v) =
      (rho (MulOpposite.op e₁)).baseChange K (base v))
    (second : ∀ v, base ((F.map (snd A A ≫ lift (1 : A ⟶ A) (𝟙 A)).op).hom v) =
      (rho (MulOpposite.op e₂)).baseChange K (base v)) :
    (F.map (MonObj.mul : A ⊗ A ⟶ A).op).hom =
      (F.map (fst A A).op).hom + (F.map (snd A A).op).hom := by
  apply specialN7Andre F
  apply LinearMap.ext
  intro v
  apply base.injective
  rw [LinearMap.add_apply, map_add, first, second, LinearMap.id_apply]
  have h : rho (MulOpposite.op e₁) + rho (MulOpposite.op e₂) = LinearMap.id := by
    rw [← map_add, ← MulOpposite.op_add, sum, MulOpposite.op_one, map_one]
    rfl
  have h' : (rho (MulOpposite.op e₁)).baseChange K +
      (rho (MulOpposite.op e₂)).baseChange K = LinearMap.id := by
    rw [← LinearMap.baseChange_add, h, LinearMap.baseChange_id]
  exact DFunLike.congr_fun h' (base v)

#print axioms specialN7AndreBase
end Q484.Crystal.NeroFirstCopy
