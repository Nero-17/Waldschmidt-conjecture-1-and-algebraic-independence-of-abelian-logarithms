import Q484.SignedFull.DirectPsiChartSeries
import Q484.Quant.Support

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Height.MarkedProjection Q484.Crystal MvPolynomial
open scoped Classical
variable {I J F V : Type} [Field F] [Fintype I] [Fintype J] [Fintype V]

theorem signed_psi_cut_count (T : ChosenTotalSeries I J V F) (cut D : ℕ)
    (ht : ∀ h, (PowerSeries.coeff h T).IsHomogeneous h)
    (hd : ∀ h ∈ Finset.range (cut+1), ∀ t ∈ chosenTotalTerms T h,
      (chosenTotalCoeff T h t).totalDegree ≤ D) :
    (∑ h ∈ Finset.range (cut+1), ∑ t ∈ chosenTotalTerms T h,
      ((chosenTotalCoeff T h t).support.card : ℝ)) ≤
      ((cut:ℝ)+1) * (((cut:ℝ)+1)^Fintype.card (MarkParam I J) * ((D:ℝ)+1)^Fintype.card V) := by
  have hrow (h : ℕ) (hh : h ∈ Finset.range (cut+1)) :
      ∑ t ∈ chosenTotalTerms T h, ((chosenTotalCoeff T h t).support.card : ℝ) ≤
        ((cut:ℝ)+1)^Fintype.card (MarkParam I J) * ((D:ℝ)+1)^Fintype.card V := by
    have hdeg : (PowerSeries.coeff h T).totalDegree ≤ cut := by
      unfold totalDegree
      refine Finset.sup_le fun t hm => ?_
      have eq : t.degree = h := by
        rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]
        exact ht h (mem_support_iff.mp hm)
      exact eq.le.trans (Nat.le_of_lt_succ (Finset.mem_range.mp hh))
    have hc : ((chosenTotalTerms T h).card : ℝ) ≤ ((cut:ℝ)+1)^Fintype.card (MarkParam I J) := by
      unfold chosenTotalTerms
      exact_mod_cast Q484.Quant.supportCardBound _ hdeg
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun t hm => ?_
    exact_mod_cast Q484.Quant.supportCardBound _ (hd h hh t hm)
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using
    Finset.sum_le_sum hrow

theorem signed_psi_chart_count [CharZero F] {K : PsiAxis I → Type}
    (g₂ : F) (n₀ : ℕ) (row col : J → I) (u : PowerSeries F)
    (e : Sigma K ≃ J) (p : MvPolynomial (Unit × P K) F) (cut D : ℕ) {B : ℝ}
    (hb : ((cut:ℝ)+1) * (((cut:ℝ)+1)^Fintype.card (MarkParam I J) *
      ((D:ℝ)+1)^Fintype.card (ChosenGenerator I J)) ≤ (2:ℝ)^B) :
    let T := psiChartSeries g₂ n₀ row col u e p
    (∀ h ∈ Finset.range (cut+1), ∀ t ∈ chosenTotalTerms T h,
      (chosenTotalCoeff T h t).totalDegree ≤ D) →
    (∑ h ∈ Finset.range (cut+1), ∑ t ∈ chosenTotalTerms T h,
      ((chosenTotalCoeff T h t).support.card : ℝ)) ≤ (2:ℝ)^B := by
  intro T hd
  exact (signed_psi_cut_count T cut D (psiChartSeries_hom g₂ n₀ row col u e p) hd).trans hb

#print axioms signed_psi_chart_count
end Q484.Signed.Direct
