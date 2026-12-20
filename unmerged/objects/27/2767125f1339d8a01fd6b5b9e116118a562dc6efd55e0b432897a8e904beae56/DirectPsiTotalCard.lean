import Q484.HeightFull.ChosenTotalIndex
import Q484.Quant.Support

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal MvPolynomial

theorem chosenTotalTerms_card {I J A F : Type} [Field F] [Fintype (MarkParam I J)]
    (P : ChosenTotalSeries I J A F) (h : ℕ)
    (hp : (PowerSeries.coeff h P).IsHomogeneous h) :
    (chosenTotalTerms P h).card ≤ (h+1)^Fintype.card (MarkParam I J) := by
  apply Q484.Quant.supportCardBound (PowerSeries.coeff h P)
  unfold MvPolynomial.totalDegree
  refine Finset.sup_le fun t ht => ?_
  have hd : t.degree = h := by
    rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]
    exact hp (mem_support_iff.mp ht)
  exact hd.le

#print axioms chosenTotalTerms_card
end Q484.Signed.Direct
