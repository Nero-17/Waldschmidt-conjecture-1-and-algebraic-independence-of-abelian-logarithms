import Q484.Crystal.ExceptionNeroSpecialN7Functor

open CategoryTheory
open scoped TensorProduct
namespace Q484.Crystal.NeroFirstCopy
universe u v u' v'
variable {C : Type u} [Category.{v} C] {M : Type u'} [Category.{v'} M]
    {k K : Type} [Field k] [Field K] [Algebra k K]
    {E V W H : Type} [AddCommGroup E] [Module k E] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module K W] [AddCommGroup H] [Module K H]
    (red : M ⥤ C) (crys : Cᵒᵖ ⥤ ModuleCat.{0} K) (dR : Mᵒᵖ ⥤ ModuleCat.{0} K)
    (compare : red.op ⋙ crys ≅ dR)
    {S T : M} (f : S ⟶ T)
    (xc : crys.obj (Opposite.op (red.obj S)) ≃ₗ[K] W)
    (yc : crys.obj (Opposite.op (red.obj T)) ≃ₗ[K] H)
    (a : dR.obj (Opposite.op S) ≃ₗ[K] (K ⊗[k] V))
    (b : dR.obj (Opposite.op T) ≃ₗ[K] (K ⊗[k] E))
    (src : W ≃ₗ[K] (K ⊗[k] V)) (x : H ≃ₗ[K] (K ⊗[k] E))

theorem specialN7PullNat
    (q : E →ₗ[k] V)
    (source : ∀ w, src (xc w) = a ((compare.hom.app (Opposite.op S)).hom w))
    (target : ∀ w, x (yc w) = b ((compare.hom.app (Opposite.op T)).hom w))
    (generic : ∀ v, q.baseChange K (b v) = a ((dR.map f.op).hom v))
    (z : H) : q.baseChange K (x z) = src (specialN7Read crys xc yc (red.map f) z) := by
  obtain ⟨w,rfl⟩ := yc.surjective z
  have h := congrArg (fun g => (ModuleCat.Hom.hom g) w) (compare.hom.naturality f.op)
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply] at h
  simp only [specialN7Read, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, source, target, generic]
  exact congrArg a h.symm

theorem specialN7QuotNat
    (phi : red.obj S ≅ red.obj T) (special : red.map f = phi.hom)
    (changeBasis : E ≃ₗ[k] V)
    (source : ∀ w, src (xc w) = a ((compare.hom.app (Opposite.op S)).hom w))
    (target : ∀ w, x (yc w) = b ((compare.hom.app (Opposite.op T)).hom w))
    (generic : ∀ v, changeBasis.toLinearMap.baseChange K (b v) = a ((dR.map f.op).hom v))
    (z : H) : changeBasis.toLinearMap.baseChange K (x z) =
      src (specialN7Red crys xc yc phi z) := by
  rw [specialN7RedApply, ← special]
  exact specialN7PullNat red crys dR compare f xc yc a b src x changeBasis.toLinearMap
    source target generic z

#print axioms specialN7PullNat
#print axioms specialN7QuotNat
end Q484.Crystal.NeroFirstCopy
