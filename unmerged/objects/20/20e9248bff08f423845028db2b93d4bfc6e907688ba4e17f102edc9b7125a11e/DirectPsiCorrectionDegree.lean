import Q484.SignedFull.DirectPsiChartSeries
import Q484.SignedFull.DirectPsiExpDegree
import Q484.SignedFull.DirectPsiHDegree
import Q484.SignedFull.DirectPsiShiftDegree

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal MvPolynomial
open scoped Classical
variable {I J F : Type} [Field F] [CharZero F]
    (g₂ : F) (n₀ : ℕ) (W : Fin 3 → ChosenTotalSeries I J (ChosenGenerator I J) F)
    (col : J → I) (j : J)

theorem psiTorusExponent_degree (hw : ∀ i, PsiLayerDegree (W i) 2 1) :
    PsiLayerDegree (psiTorusExponent g₂ n₀ W col j) 2 0 := by
  unfold psiTorusExponent
  refine PsiLayerDegree.add ?_ (psiHExponent_degree g₂ W (col j) hw)
  intro n t
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  split
  · next h =>
    subst n
    rw [mul_one, coeff_C_mul, MvPolynomial.coeff_X]
    split
    · rw [mul_one]
      exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X]; decide)
    · simp
  · simp

theorem psiTorusExp_degree (sign : Bool) (hw : ∀ i, PsiLayerDegree (W i) 2 1) :
    PsiLayerDegree (psiTorusExp g₂ n₀ W col j sign) 2 0 := by
  have h0 := psiTorusExponent_zero g₂ n₀ W col j
  have h := psiTorusExponent_degree g₂ n₀ W col j hw
  cases sign
  · exact psiExp_neg_degree h0 h
  · exact psiExp_degree h0 h

theorem psiCorrection_degree (row col : J → I) (u : PowerSeries F) (j : J) (sign : Bool) :
    PsiLayerDegree (psiCorrection g₂ n₀ row col u j sign) 2 0 :=
  (psiScalarUnit_degree J (col j) (if sign then u else u⁻¹)).mul
    (psiTorusExp_degree g₂ n₀ _ col j sign (directPsiShift_degree n₀ g₂ (row j)))

#print axioms psiCorrection_degree
end Q484.Signed.Direct
