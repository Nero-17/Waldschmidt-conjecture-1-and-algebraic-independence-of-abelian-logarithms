import Q484.Crystal.ExceptionNeroFirstRowArrow

namespace Q484.Crystal.NeroFirstCopy
open Module TensorProduct
set_option backward.isDefEq.respectTransparency true

theorem firstArrowReverse {k K H T E : Type} [Field k] [Field K] [Algebra k K]
    [AddCommGroup H] [Module K H] [AddCommGroup T] [Module k T]
    [AddCommGroup E] [Module k E]
    (b : Basis (Fin 2) K H) (f : Basis (Fin 2) k T) (d : Basis (Fin 2) k E)
    (qmap : T →ₗ[k] E) (y : H ≃ₗ[K] (K ⊗[k] T)) (x : H ≃ₗ[K] (K ⊗[k] E))
    (A : Module.End K H)
    (h : (LinearMap.toMatrix b (f.baseChange K) y.toLinearMap).transpose *
        (LinearMap.toMatrix f d qmap).transpose.map (algebraMap k K) =
      (LinearMap.toMatrix b b A).transpose *
        (LinearMap.toMatrix b (d.baseChange K) x.toLinearMap).transpose) :
    ∀ z, (qmap.baseChange K) (y z) = x (A z) := by
  have hm : (LinearMap.toMatrix f d qmap).transpose.map (algebraMap k K) =
      (LinearMap.toMatrix (f.baseChange K) (d.baseChange K)
        (qmap.baseChange K)).transpose := by
    ext i j
    simp [LinearMap.toMatrix_apply, Algebra.smul_def]
  rw [hm, ← Matrix.transpose_mul, ← Matrix.transpose_mul,
    ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp] at h
  have eq := (LinearMap.toMatrix b (d.baseChange K)).injective
    (Matrix.transpose_injective h)
  exact fun z => LinearMap.congr_fun eq z

#print axioms firstArrowReverse
end Q484.Crystal.NeroFirstCopy

