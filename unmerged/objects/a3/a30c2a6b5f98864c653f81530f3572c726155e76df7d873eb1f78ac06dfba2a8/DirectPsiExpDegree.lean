import Q484.SignedFull.DirectPsiLayerDegree
import Q484.SignedFull.DirectPsiScalarUnit
import Q484.SignedFull.DirectPsiExp

namespace Q484.Signed.Direct
open MvPolynomial
open scoped Classical
variable {I V A F : Type} [Field F]

theorem psiScalarUnit_degree (J : Type) (j : I) (u : PowerSeries F) :
    PsiLayerDegree (psiScalarUnit J j u) 2 0 := by
  intro h t
  rw [psiScalarUnit_coeff, mul_comm, coeff_C_mul, MvPolynomial.coeff_X_pow]
  split <;> simp

variable [CharZero F] {P : PowerSeries (MvPolynomial V (MvPolynomial A F))}

theorem psiExp_degree (h0 : PowerSeries.constantCoeff P = 0)
    (hp : PsiLayerDegree P 2 0) : PsiLayerDegree (psiExp P) 2 0 := by
  intro h t
  rw [psiExp_coeff P h0, coeff_sum]
  refine totalDegree_finsetSum_le fun k _ => ?_
  rw [coeff_C_mul]
  refine (totalDegree_mul _ _).trans ?_
  simpa only [totalDegree_C,zero_add,mul_zero] using hp.pow k h t

theorem psiExp_neg_degree (h0 : PowerSeries.constantCoeff P = 0)
    (hp : PsiLayerDegree P 2 0) : PsiLayerDegree (psiExp (-P)) 2 0 := by
  apply psiExp_degree (by simp [h0])
  intro h t
  rw [map_neg,MvPolynomial.coeff_neg,totalDegree_neg]
  exact hp h t

#print axioms psiScalarUnit_degree
#print axioms psiExp_degree
#print axioms psiExp_neg_degree
end Q484.Signed.Direct


