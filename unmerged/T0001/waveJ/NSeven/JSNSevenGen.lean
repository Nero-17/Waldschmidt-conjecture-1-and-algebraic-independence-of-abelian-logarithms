import JMNSevenGen
open scoped TensorProduct
namespace Q484.Main
theorem jsPolynomialBaseChange
    {K M A C σ : Type} [Field K] [Field M] [Algebra K M]
    [CommRing A] [CommRing C] [Algebra K A] [Algebra M C]
    [Algebra K C] [IsScalarTower K M C]
    (X : σ → A) (j : A →ₐ[K] C)
    (e : (M ⊗[K] A) ≃ₐ[M] C)
    (hj : ∀ a, e ((1 : M) ⊗ₜ[K] a) = j a)
    (p : MvPolynomial σ K) :
    MvPolynomial.aeval (R := M)
      (fun i => e ((1 : M) ⊗ₜ[K] X i))
      (MvPolynomial.map (algebraMap K M) p) =
    j (MvPolynomial.aeval (R := K) X p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.map_C, MvPolynomial.aeval_C, j.commutes]
    exact (IsScalarTower.algebraMap_apply K M C c).symm
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, MvPolynomial.map_X, MvPolynomial.aeval_X, hj, map_mul, map_mul, MvPolynomial.aeval_X]
end Q484.Main
