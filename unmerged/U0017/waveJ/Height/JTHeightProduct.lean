import Mathlib

namespace Q484.Height.SegreChart

open MvPolynomial
open scoped TensorProduct

variable (K : Type) [Field K] (U V : Type)

noncomputable def joinFactors :
    (MvPolynomial U K ⊗[K] MvPolynomial V K) →ₐ[K] MvPolynomial (U ⊕ V) K :=
  Algebra.TensorProduct.lift (rename Sum.inl) (rename Sum.inr)
    (fun _ _ => Commute.all _ _)

noncomputable def splitFactors :
    MvPolynomial (U ⊕ V) K →ₐ[K] (MvPolynomial U K ⊗[K] MvPolynomial V K) :=
  aeval (Sum.elim (fun u => X u ⊗ₜ[K] (1 : MvPolynomial V K))
    (fun v => (1 : MvPolynomial U K) ⊗ₜ[K] X v))

theorem join_split :
    (joinFactors K U V).comp (splitFactors K U V) = AlgHom.id K _ := by
  ext i
  cases i <;> simp [joinFactors, splitFactors]

theorem split_join :
    (splitFactors K U V).comp (joinFactors K U V) = AlgHom.id K _ := by
  ext i <;> simp [joinFactors, splitFactors, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply]

noncomputable def productChartEquiv {I J : Type} (a : I) (b : J) :
    (MvPolynomial {i : I // i ≠ a} K ⊗[K] MvPolynomial {j : J // j ≠ b} K) ≃ₐ[K]
      MvPolynomial ({i : I // i ≠ a} ⊕ {j : J // j ≠ b}) K :=
  AlgEquiv.ofAlgHom (joinFactors K _ _) (splitFactors K _ _)
    (join_split K _ _) (split_join K _ _)

variable {I J : Type} (a : I) (b : J)

theorem productChartEquiv_left (p : MvPolynomial {i : I // i ≠ a} K) :
    productChartEquiv K a b (p ⊗ₜ[K] 1) = rename Sum.inl p := by
  change joinFactors K _ _ (p ⊗ₜ[K] 1) = _
  simp [joinFactors]

theorem productChartEquiv_right (p : MvPolynomial {j : J // j ≠ b} K) :
    productChartEquiv K a b (1 ⊗ₜ[K] p) = rename Sum.inr p := by
  change joinFactors K _ _ (1 ⊗ₜ[K] p) = _
  simp [joinFactors]

#print axioms productChartEquiv
end Q484.Height.SegreChart
