import Q484.Crystal.ExceptionNeroSpecialN7Projectors
import Q484.Crystal.ExceptionNeroSpecialN7AndreBase

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 2600000

theorem specialN7AndreEnd {L K : Type} [Field L] [Field K]
    (F : (Over (Spec (.of L)))ᵒᵖ ⥤ ModuleCat.{0} K)
    {A : Over (Spec (.of L))} [GrpObj A]
    {G B D U : Type} [AddCommGroup G] [Field B] [Algebra B K]
    [Ring D] [AddCommGroup U] [Module B U]
    (S : Subring (AddMonoid.End (G × G))) (inclEnd : S →+* D)
    (e₁ e₂ : S)
    (h₁ : ∀ x y, e₁.val (x,y) = (x,0))
    (h₂ : ∀ x y, e₂.val (x,y) = (0,y))
    (rho : Dᵐᵒᵖ →+* Module.End B U)
    (base : F.obj (Opposite.op (A ⊗ A)) ≃ₗ[K] (K ⊗[B] U))
    (first : ∀ v, base ((F.map (fst A A ≫ lift (𝟙 A) (1 : A ⟶ A)).op).hom v) =
      (rho (MulOpposite.op (inclEnd e₁))).baseChange K (base v))
    (second : ∀ v, base ((F.map (snd A A ≫ lift (1 : A ⟶ A) (𝟙 A)).op).hom v) =
      (rho (MulOpposite.op (inclEnd e₂))).baseChange K (base v)) :
    (F.map (MonObj.mul : A ⊗ A ⟶ A).op).hom =
      (F.map (fst A A).op).hom + (F.map (snd A A).op).hom :=
  specialN7AndreBase F (A := A) rho (inclEnd e₁) (inclEnd e₂)
    (specialN7ProjectorsEnd S inclEnd e₁ e₂ h₁ h₂) base first second

#print axioms specialN7AndreEnd
end Q484.Crystal.NeroFirstCopy
