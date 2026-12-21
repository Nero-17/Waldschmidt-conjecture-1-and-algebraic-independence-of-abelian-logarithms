import JTHeightProduct
import JLHeightRing

namespace Q484.Height.SegreChart

open MvPolynomial CategoryTheory AlgebraicGeometry
open scoped TensorProduct

variable {I J : Type} (K : Type) [Field K] (a : I) (b : J)
  [DecidableEq I] [DecidableEq J]

noncomputable def tensorChartMap :
    MvPolynomial {ij : I × J // ij ≠ (a,b)} K →ₐ[K]
      (MvPolynomial {i : I // i ≠ a} K ⊗[K] MvPolynomial {j : J // j ≠ b} K) :=
  (productChartEquiv K a b).symm.toAlgHom.comp (chartMap K a b)

theorem tensorChartMap_X (ij : {ij : I × J // ij ≠ (a,b)}) :
    tensorChartMap K a b (X ij) =
      (if hi : ij.val.1 = a then 1 else X (⟨ij.val.1, hi⟩ : {i : I // i ≠ a})) ⊗ₜ[K]
      (if hj : ij.val.2 = b then 1 else X (⟨ij.val.2, hj⟩ : {j : J // j ≠ b})) := by
  apply (productChartEquiv K a b).injective
  change productChartEquiv K a b ((productChartEquiv K a b).symm
    (chartMap K a b (X ij))) = _
  rw [AlgEquiv.apply_symm_apply]
  change chartMap K a b (X ij) = joinFactors K _ _ _
  by_cases hi : ij.val.1 = a <;> by_cases hj : ij.val.2 = b <;>
    simp [chartMap, joinFactors, hi, hj]

theorem tensorChartMap_surjective : Function.Surjective (tensorChartMap K a b) :=
  (productChartEquiv K a b).symm.surjective.comp (chartMap_surjective K a b)

noncomputable def tensorChartSpec :
    Spec (.of (MvPolynomial {i : I // i ≠ a} K ⊗[K] MvPolynomial {j : J // j ≠ b} K)) ⟶
      Spec (.of (MvPolynomial {ij : I × J // ij ≠ (a,b)} K)) :=
  Spec.map (CommRingCat.ofHom (tensorChartMap K a b).toRingHom)

instance tensorChartSpec_closed : IsClosedImmersion (tensorChartSpec K a b) :=
  IsClosedImmersion.spec_of_surjective
    (CommRingCat.ofHom (tensorChartMap K a b).toRingHom) (tensorChartMap_surjective K a b)

#print axioms tensorChartMap_X
#print axioms tensorChartSpec_closed
end Q484.Height.SegreChart
