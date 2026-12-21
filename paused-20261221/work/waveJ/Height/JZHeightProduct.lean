import JXHeightProduct

namespace Q484.Height.SegreChart
open MvPolynomial
open scoped TensorProduct

variable {I J : Type} (K : Type) [Field K] (a : I) (b : J)
  [DecidableEq I] [DecidableEq J]

theorem tensorRatio_factor (i : I) (j : J) :
    tensorRatio K a b i j = tensorRatio K a b i b * tensorRatio K a b a j := by
  simp [tensorRatio, pivotRatio, Algebra.TensorProduct.tmul_mul_tmul]

variable {R : Type} [CommRing R] [Algebra K R]

noncomputable def axisEval (z : I → J → R) :
    (MvPolynomial {i : I // i ≠ a} K ⊗[K]
      MvPolynomial {j : J // j ≠ b} K) →ₐ[K] R :=
  Algebra.TensorProduct.lift
    (aeval (fun i : {i : I // i ≠ a} => z i.val b))
    (aeval (fun j : {j : J // j ≠ b} => z a j))
    (fun _ _ => Commute.all _ _)

theorem axisEval_ratio (z : I → J → R) (hp : z a b = 1) (i : I) (j : J) :
    axisEval K a b z (tensorRatio K a b i j) = z i b * z a j := by
  by_cases hi : i = a <;> by_cases hj : j = b <;>
    simp [axisEval, tensorRatio, pivotRatio, hi, hj, hp]

theorem axisEval_axes (z : I → J → R) (hp : z a b = 1) :
    (∀ i, axisEval K a b z (tensorRatio K a b i b) = z i b) ∧
    (∀ j, axisEval K a b z (tensorRatio K a b a j) = z a j) := by
  constructor <;> intro v <;> rw [axisEval_ratio K a b z hp] <;> simp [hp]

theorem tensor_graph_unique
    (f : MvPolynomial {ij : I × J // ij ≠ (a,b)} K →ₐ[K] R)
    (z : I → J → R) (hp : z a b = 1)
    (hf : ∀ ij : {ij : I × J // ij ≠ (a,b)}, f (X ij) = z ij.val.1 ij.val.2)
    (hm : ∀ i j, z i j * z a b = z i b * z a j) :
    ∃! g : (MvPolynomial {i : I // i ≠ a} K ⊗[K]
      MvPolynomial {j : J // j ≠ b} K) →ₐ[K] R,
      g.comp (tensorChartMap K a b) = f := by
  have h : (axisEval K a b z).comp (tensorChartMap K a b) = f := by
    ext ij
    rw [AlgHom.comp_apply, hf, tensorChartMap_X]
    change axisEval K a b z (tensorRatio K a b ij.val.1 ij.val.2) = _
    rw [axisEval_ratio K a b z hp]
    simpa [hp] using (hm ij.val.1 ij.val.2).symm
  refine ⟨axisEval K a b z, h, ?_⟩
  intro g hg
  apply AlgHom.ext
  intro p
  obtain ⟨q, rfl⟩ := tensorChartMap_surjective K a b p
  exact DFunLike.congr_fun (hg.trans h.symm) q

#print axioms tensor_graph_unique
end Q484.Height.SegreChart
