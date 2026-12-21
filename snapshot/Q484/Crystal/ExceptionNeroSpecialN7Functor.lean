import Mathlib
open CategoryTheory
namespace Q484.Crystal.NeroFirstCopy
noncomputable section
universe u v
variable {C : Type u} [Category.{v} C] {K : Type} [Field K]
    (F : Cᵒᵖ ⥤ ModuleCat.{0} K) {X Y Z : C}
    {U V W : Type} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (x : F.obj (Opposite.op X) ≃ₗ[K] U)
    (y : F.obj (Opposite.op Y) ≃ₗ[K] V)
    (z : F.obj (Opposite.op Z) ≃ₗ[K] W)

def specialN7Read (a : X ⟶ Y) : V →ₗ[K] U :=
  x.toLinearMap.comp ((F.map a.op).hom.comp y.symm.toLinearMap)

theorem specialN7ReadComp (a : X ⟶ Y) (b : Y ⟶ Z) (w : W) :
    specialN7Read F x z (a ≫ b) w =
    specialN7Read F x y a (specialN7Read F y z b w) := by
  simp only [specialN7Read, op_comp, Functor.map_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

theorem specialN7ReadId (w : U) : specialN7Read F x x (𝟙 X) w = w := by
  simp [specialN7Read]

def specialN7Red (a : X ≅ Y) : V ≃ₗ[K] U :=
  LinearEquiv.ofLinear (specialN7Read F x y a.hom) (specialN7Read F y x a.inv)
    (by
      apply LinearMap.ext
      intro w
      rw [LinearMap.comp_apply, ← specialN7ReadComp, a.hom_inv_id]
      exact specialN7ReadId F x w)
    (by
      apply LinearMap.ext
      intro w
      rw [LinearMap.comp_apply, ← specialN7ReadComp, a.inv_hom_id]
      exact specialN7ReadId F y w)

theorem specialN7RedApply (a : X ≅ Y) (w : V) :
    specialN7Red F x y a w = specialN7Read F x y a.hom w := rfl

#print axioms specialN7Red
end
end Q484.Crystal.NeroFirstCopy
