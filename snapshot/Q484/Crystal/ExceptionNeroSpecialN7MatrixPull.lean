import Q484.Crystal.ExceptionNeroSpecialN7JointExtend
open CategoryTheory Module
namespace Q484.Crystal.NeroFirstCopy
universe u v

theorem specialN7MatrixPull {M : Type u} [Category.{v} M]
    {k : Type} [Field k] {E V : Type}
    [AddCommGroup E] [Module k E] [AddCommGroup V] [Module k V]
    (d : Mᵒᵖ ⥤ ModuleCat.{0} k) {S T : M} (f : S ⟶ T)
    (a : d.obj (Opposite.op S) ≃ₗ[k] V)
    (b : d.obj (Opposite.op T) ≃ₗ[k] E)
    (e : Basis (Fin 2) k E) (v : Basis (Fin 2) k V)
    (q : E →ₗ[k] V) (A : Matrix (Fin 2) (Fin 2) k)
    (matrix : (LinearMap.toMatrix e v q).transpose = A)
    (pull : (LinearMap.toMatrix e v
      (a.toLinearMap.comp ((d.map f.op).hom.comp b.symm.toLinearMap))).transpose = A) :
    q = a.toLinearMap.comp ((d.map f.op).hom.comp b.symm.toLinearMap) := by
  apply (LinearMap.toMatrix e v).injective
  exact congrArg Matrix.transpose (matrix.trans pull.symm)

#print axioms specialN7MatrixPull
end Q484.Crystal.NeroFirstCopy
