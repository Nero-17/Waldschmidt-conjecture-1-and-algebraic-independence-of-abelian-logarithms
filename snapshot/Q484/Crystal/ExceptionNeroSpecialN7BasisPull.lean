import Mathlib

open CategoryTheory
open scoped TensorProduct
namespace Q484.Crystal.NeroFirstCopy
universe u v
variable {M : Type u} [Category.{v} M]
    {k K : Type} [Field k] [Field K] [Algebra k K]
    {E V : Type} [AddCommGroup E] [Module k E] [AddCommGroup V] [Module k V]

theorem specialN7BasisPull
    (dR : Mᵒᵖ ⥤ ModuleCat.{0} K) {S T : M} (f : S ⟶ T)
    (a : dR.obj (Opposite.op S) ≃ₗ[K] (K ⊗[k] V))
    (b : dR.obj (Opposite.op T) ≃ₗ[K] (K ⊗[k] E))
    (q : E →ₗ[k] V) {ι : Type} (bE : Module.Basis ι k E)
    (basis : ∀ i, q.baseChange K (bE.baseChange K i) =
      a ((dR.map f.op).hom (b.symm (bE.baseChange K i)))) :
    ∀ v, q.baseChange K (b v) = a ((dR.map f.op).hom v) := by
  have h : q.baseChange K =
      a.toLinearMap.comp ((dR.map f.op).hom.comp b.symm.toLinearMap) := by
    apply (bE.baseChange K).ext
    intro i
    exact basis i
  intro v
  obtain ⟨w, rfl⟩ := b.symm.surjective v
  rw [LinearEquiv.apply_symm_apply]
  exact DFunLike.congr_fun h w

#print axioms specialN7BasisPull
end Q484.Crystal.NeroFirstCopy
