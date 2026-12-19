import Mathlib
open CategoryTheory
open scoped TensorProduct
namespace Q484.Crystal.NeroFirstCopy
noncomputable section
universe u v
variable (k K : Type) [Field k] [Field K] [Algebra k K]

def specialN7Extend : ModuleCat.{0} k ⥤ ModuleCat.{0} K where
  obj V := ModuleCat.of K (K ⊗[k] V)
  map f := ModuleCat.ofHom (f.hom.baseChange K)
  map_id V := by
    apply ModuleCat.hom_ext
    change (LinearMap.id : V →ₗ[k] V).baseChange K = LinearMap.id
    rw [LinearMap.baseChange_id]
  map_comp f g := by
    apply ModuleCat.hom_ext
    change (g.hom.comp f.hom).baseChange K =
      (g.hom.baseChange K).comp (f.hom.baseChange K)
    rw [LinearMap.baseChange_comp]

variable {k K} {M : Type u} [Category.{v} M]
    {E V : Type} [AddCommGroup E] [Module k E] [AddCommGroup V] [Module k V]

theorem specialN7ExtendPull (d : Mᵒᵖ ⥤ ModuleCat.{0} k)
    {S T : M} (f : S ⟶ T)
    (a : d.obj (Opposite.op S) ≃ₗ[k] V)
    (b : d.obj (Opposite.op T) ≃ₗ[k] E)
    (q : E →ₗ[k] V)
    (h : q = a.toLinearMap.comp ((d.map f.op).hom.comp b.symm.toLinearMap))
    (w : (d ⋙ specialN7Extend k K).obj (Opposite.op T)) :
    q.baseChange K ((b.toLinearMap.baseChange K) w) =
      a.toLinearMap.baseChange K (((d ⋙ specialN7Extend k K).map f.op).hom w) := by
  have e : q.comp b.toLinearMap = a.toLinearMap.comp (d.map f.op).hom := by
    rw [h]
    ext z
    simp
  have hK := congrArg (fun l => LinearMap.baseChange K l) e
  simp only [LinearMap.baseChange_comp] at hK
  exact DFunLike.congr_fun hK w

#print axioms specialN7ExtendPull
end
end Q484.Crystal.NeroFirstCopy
