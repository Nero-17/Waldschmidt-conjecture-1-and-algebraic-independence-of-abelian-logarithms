import Q484.Crystal.LocalVectorBase23
import Q484.Crystal.LocalVector23
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace Q484.Crystal

theorem localModelAction23 {F D K W H J : Type*} [Field F] [NormedField D] [NormedField K]
    [AddCommGroup W] [Module D W] [AddCommGroup H] [Module K H]
    [Fintype J] [DecidableEq J]
    (i : F →+* D) (d : D →+* K) (σ : F →+* K) (hi : DenseRange i)
    (hd : Continuous d) (hs : σ = d.comp i)
    (f : Module.Basis J D W) (g : Module.Basis J K H)
    (T : W →ₛₗ[d] H) (ht : ∀ j, T (f j) = g j)
    (P₀ : Module.End D W) (P : Module.End K H)
    (hp : ∀ z, T (P₀ z) = P (T z)) (r s : J) :
    LinearMap.toMatrix g g P r s ∈ NeroFirstCopy.fixedUniqueClosure σ := by
  rw [LinearMap.toMatrix_apply]
  have hz := localVectorBase23 d f g T ht (P₀ (f s))
  rw [hp, ht] at hz
  exact localVector23 i d σ hi hd hs g (P (g s))
    (fun j => f.repr (P₀ (f s)) j) hz r

#print axioms localModelAction23
end Q484.Crystal
