import Mathlib.LinearAlgebra.Basis.Basic

namespace Q484.Crystal

theorem localVectorBase23 {ι D K W W' : Type*} [Fintype ι] [Field D] [Field K]
    [AddCommGroup W] [Module D W] [AddCommGroup W'] [Module K W']
    (d : D →+* K) (f : Module.Basis ι D W) (g : Module.Basis ι K W')
    (T : W →ₛₗ[d] W') (h : ∀ i, T (f i) = g i) (z : W) :
    T z = ∑ i, d (f.repr z i) • g i := by
  calc
    T z = T (∑ i, f.repr z i • f i) := congrArg T (f.sum_repr z).symm
    _ = ∑ i, d (f.repr z i) • g i := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smulₛₗ, h]

#print axioms localVectorBase23
end Q484.Crystal
