import Q484.SignedFull.DirectPsiChartDegree
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Height.MarkedProjection Q484.Crystal MvPolynomial
noncomputable section
variable {I J F : Type} [Field F] [CharZero F] (g₂ : I → F) (n₀ : ℕ)
    (row col : J → I) (u : I → PowerSeries F) {K : PsiAxis I → Type} (e : Sigma K ≃ J)

def psiManyChartSeries (p : MvPolynomial (Unit × P K) F) : PsiSeries I J F :=
  psiTotal row col (fun i => directPsiShift n₀ (g₂ i) i)
    (fun j => psiCorrection (g₂ (row j)) n₀ row col (u (row j)) j) (psiChartPoly e p)

theorem psiManyChartSeries_degree (p : MvPolynomial (Unit × P K) F) :
    PsiLayerDegree (psiManyChartSeries g₂ n₀ row col u e p) 2 p.totalDegree :=
  psiTotal_degree e row col _ _ (fun i => directPsiShift_degree n₀ (g₂ i) i)
    (fun j => psiCorrection_degree (g₂ (row j)) n₀ row col (u (row j)) j) p

theorem psiManyChartSeries_hom (p : MvPolynomial (Unit × P K) F) :
    ∀ h, (PowerSeries.coeff h (psiManyChartSeries g₂ n₀ row col u e p)).IsHomogeneous h :=
  psiTotal_hom row col _ _ (fun i => directPsiShift_homogeneous n₀ (g₂ i) i)
    (fun j => psiCorrection_hom (g₂ (row j)) n₀ row col (u (row j)) j) (psiChartPoly e p)

theorem psiManyChartSeries_const (g : F) (v : PowerSeries F) (p : MvPolynomial (Unit × P K) F) :
    psiManyChartSeries (fun _ => g) n₀ row col (fun _ => v) e p =
      psiChartSeries g n₀ row col v e p := rfl

#print axioms psiManyChartSeries_degree
#print axioms psiManyChartSeries_hom
end
end Q484.Signed.Direct
