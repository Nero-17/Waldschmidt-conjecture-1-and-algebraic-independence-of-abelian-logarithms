import Q484.Crystal.LocalVectorBase23
import Q484.Crystal.LocalVector23
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace Q484.Crystal

theorem pairRealCupU23 {F D K C₀ E₀ C E : Type}
    [Field F] [NormedField D] [NormedField K] [Algebra F K]
    [AddCommGroup C₀] [Module D C₀] [AddCommGroup E₀] [Module D E₀]
    [AddCommGroup C] [Module K C] [AddCommGroup E] [Module K E]
    (i : F →+* D) (d : D →+* K) (hi : DenseRange i) (hd : Continuous d)
    (hs : algebraMap F K = d.comp i)
    (ref₀ : Module.Basis (Fin 2) D C₀) (w₀ : Module.Basis (Fin 2) D E₀)
    (ref : Module.Basis (Fin 2) K C) (w : Module.Basis (Fin 2) K E)
    (T : C₀ →ₛₗ[d] C) (Y : E₀ →ₛₗ[d] E)
    (hT : ∀ j, T (ref₀ j) = ref j) (hY : ∀ j, Y (w₀ j) = w j)
    (cmp₀ : C₀ ≃ₗ[D] E₀) (comparison : C ≃ₗ[K] E)
    (comm : ∀ x, comparison (T x) = Y (cmp₀ x)) :
    ∀ r c, LinearMap.toMatrix w ref comparison.symm.toLinearMap r c ∈
      NeroFirstCopy.fixedUniqueClosure (algebraMap F K) := by
  intro r c
  rw [LinearMap.toMatrix_apply]
  change ref.repr (comparison.symm (w c)) r ∈
    NeroFirstCopy.fixedUniqueClosure (algebraMap F K)
  have eq : comparison.symm (w c) = T (cmp₀.symm (w₀ c)) := by
    apply comparison.injective
    rw [comparison.apply_symm_apply, comm, cmp₀.apply_symm_apply, hY]
  rw [eq]
  exact localVector23 i d (algebraMap F K) hi hd hs ref _
    (fun j => ref₀.repr (cmp₀.symm (w₀ c)) j)
    (localVectorBase23 d ref₀ ref T hT (cmp₀.symm (w₀ c))) r

#print axioms pairRealCupU23
end Q484.Crystal
