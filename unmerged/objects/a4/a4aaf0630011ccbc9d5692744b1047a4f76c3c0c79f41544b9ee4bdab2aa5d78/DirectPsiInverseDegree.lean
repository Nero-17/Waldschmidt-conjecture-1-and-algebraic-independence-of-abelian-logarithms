import Q484.SignedFull.DirectPsiInverse
import Q484.SignedFull.DirectPsiLayerDegree

namespace Q484.Signed.Direct
open MvPolynomial
open scoped Classical
variable {V A F : Type} [Field F]

theorem psiInverse_degree (i : V) {Z : PowerSeries (MvPolynomial V (MvPolynomial A F))}
    (hz : PsiLayerDegree Z 2 1) : PsiLayerDegree (psiInverse i Z) 2 1 := by
  intro h t
  rw [psiInverse,PowerSeries.coeff_mk,coeff_sum]
  refine totalDegree_finsetSum_le fun n hn => ?_
  have ht : n < h := Finset.mem_range.mp hn
  rw [MvPolynomial.coeff_neg,totalDegree_neg,coeff_mul]
  refine totalDegree_finsetSum_le fun uv _ => ?_
  rw [coeff_X_pow]
  split
  · rw [one_mul]
    exact (hz.pow n (h-(n+1)) uv.2).trans (by omega)
  · simp

#print axioms psiInverse_degree
end Q484.Signed.Direct

