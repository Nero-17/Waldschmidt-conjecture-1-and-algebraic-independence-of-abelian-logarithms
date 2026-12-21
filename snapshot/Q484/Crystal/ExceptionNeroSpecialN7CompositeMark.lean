import Q484.Crystal.ExceptionNeroSpecialN7MarkedNat
open CategoryTheory
open scoped TensorProduct
namespace Q484.Crystal.NeroFirstCopy
universe u v
variable {C : Type u} [Category.{v} C] {X Y Z : C}
    {k K : Type} [Field k] [Field K] [Algebra k K]
    {E V W H R : Type} [AddCommGroup E] [Module k E] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module K W] [AddCommGroup H] [Module K H]
    [AddCommGroup R] [Module K R]

theorem specialN7CompositeMark
    (crys : Cᵒᵖ ⥤ ModuleCat.{0} K)
    (xc : crys.obj (Opposite.op X) ≃ₗ[K] W)
    (yc : crys.obj (Opposite.op Y) ≃ₗ[K] H)
    (phi : X ≅ Y) (m : Z ≅ X)
    (compare : crys.obj (Opposite.op Z) ≃ₗ[K] R)
    (a : R ≃ₗ[K] (K ⊗[k] V)) (b : R ≃ₗ[K] (K ⊗[k] E))
    (src : W ≃ₗ[K] (K ⊗[k] V)) (x : H ≃ₗ[K] (K ⊗[k] E))
    (changeBasis : E ≃ₗ[k] V)
    (source : ∀ w, src (xc w) = a (compare ((crys.map m.hom.op).hom w)))
    (target : ∀ w, x (yc w) = b (compare ((crys.map m.hom.op).hom
      ((crys.map phi.hom.op).hom w))))
    (generic : ∀ v, changeBasis.toLinearMap.baseChange K (b v) = a v)
    (z : H) : changeBasis.toLinearMap.baseChange K (x z) =
      src (specialN7Red crys xc yc phi z) := by
  refine specialN7MarkedNat crys xc yc phi m (m.trans phi) rfl compare a b src x
    changeBasis source ?_ generic z
  intro w
  rw [Iso.trans_hom, op_comp, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
  exact target w

#print axioms specialN7CompositeMark
end Q484.Crystal.NeroFirstCopy
