import Q484.SignedFull.DirectPsiTotal
import Q484.SignedFull.DirectPsiShift
import Q484.SignedFull.DirectPsiTorus
import Q484.SignedFull.DirectPsiScalarUnit
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Height.MarkedProjection Q484.Crystal MvPolynomial
noncomputable section
variable {I J F : Type} [Field F] [CharZero F]
    (g₂ : F) (n₀ : ℕ) (row col : J → I) (u : PowerSeries F)

def psiCorrection (j : J) (sign : Bool) : PsiSeries I J F :=
  psiScalarUnit J (col j) (if sign then u else u⁻¹) *
    psiTorusExp g₂ n₀ (directPsiShift n₀ g₂ (row j)) col j sign

theorem psiCorrection_hom (j : J) (sign : Bool) :
    ∀ h, (PowerSeries.coeff h (psiCorrection g₂ n₀ row col u j sign)).IsHomogeneous h :=
  psiHom_mul (psiScalarUnit_homogeneous J (col j) _) (psiTorusExp_homogeneous g₂ n₀
    (directPsiShift n₀ g₂ (row j)) col j sign (directPsiShift_homogeneous n₀ g₂ (row j)))
theorem psiCorrection_inv (hu : PowerSeries.constantCoeff u = 1) (j : J) :
    psiCorrection g₂ n₀ row col u j true * psiCorrection g₂ n₀ row col u j false = 1 := by
  simp only [psiCorrection, Bool.false_eq_true, if_false, if_true]
  rw [mul_mul_mul_comm, psiScalarUnit_mul_inv J (col j) u hu, psiTorusExp_mul_neg, one_mul]

variable {K : PsiAxis I → Type} (e : Sigma K ≃ J)
def psiChartSeries (p : MvPolynomial (Unit × P K) F) : PsiSeries I J F :=
  psiTotal row col (directPsiShift n₀ g₂) (psiCorrection g₂ n₀ row col u) (psiChartPoly e p)

theorem psiChartSeries_hom (p : MvPolynomial (Unit × P K) F) :
    ∀ h, (PowerSeries.coeff h (psiChartSeries g₂ n₀ row col u e p)).IsHomogeneous h :=
  psiTotal_hom row col _ _ (directPsiShift_homogeneous n₀ g₂)
    (psiCorrection_hom g₂ n₀ row col u) (psiChartPoly e p)

theorem psiChartSeries_cut [Nonempty (MarkParam I J)] (p : MvPolynomial (Unit × P K) F)
    (c : I → F) (cut : ℕ) :
    let T := psiChartSeries g₂ n₀ row col u e p
    chosenPsiCut (chosenTotalTerms T) (chosenTotalCoeff T) chosenTotalIndex c cut =
      ∑ h ∈ Finset.range (cut+1), chosenTotalMap c (PowerSeries.coeff h T) :=
  chosenTotalCut _ (psiChartSeries_hom g₂ n₀ row col u e p) c cut
#print axioms psiCorrection_inv
#print axioms psiChartSeries_cut
end
end Q484.Signed.Direct

