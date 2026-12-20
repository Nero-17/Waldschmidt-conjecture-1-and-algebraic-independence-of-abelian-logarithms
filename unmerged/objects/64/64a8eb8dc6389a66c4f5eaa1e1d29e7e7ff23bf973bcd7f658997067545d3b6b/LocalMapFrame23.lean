import Mathlib.LinearAlgebra.Matrix.ToLin

namespace Q484.Crystal

theorem localMapFrame23 {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W)
    (b : Module.Basis (Fin 2) K V) (c : Module.Basis (Fin 2) K W) (z : V) :
    (LinearMap.toMatrix b c f).mulVec (fun i => b.repr z i) =
      (fun i => c.repr (f z) i) := by
  exact LinearMap.toMatrix_mulVec_repr b c f z

#print axioms localMapFrame23
end Q484.Crystal
