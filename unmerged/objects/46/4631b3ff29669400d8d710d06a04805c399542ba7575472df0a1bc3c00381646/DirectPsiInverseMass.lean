import Q484.SignedFull.DirectPsiInverse
import Q484.SignedFull.DirectPsiLayerMass

namespace Q484.Signed.Direct
open Q484.Smooth MvPolynomial
variable {V A F : Type} [Field F] (φ : F →+* ℂ)

private theorem psiNegXPow (i : V) (n : ℕ) :
    psiPolyMass φ (-(X i ^ n) : MvPolynomial V (MvPolynomial A F)) ≤ 1 := by
  have e : (-(X i ^ n) : MvPolynomial V (MvPolynomial A F)) =
      monomial (Finsupp.single i n) (-1) := by
    rw [map_neg,monomial_single_eq_C_mul_X_pow,map_one,one_mul]
  rw [e]
  refine (psiPolyMass_monomial φ _ _).trans ?_
  rw [map_neg,map_one,← map_one (C : ℂ →+* MvPolynomial A ℂ),← map_neg]
  simpa using (simplexMass_C (ι := A) (-1))
