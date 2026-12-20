import Q484.SignedFull.DirectPsiTotal
import Q484.SignedFull.DirectPsiInverseDegree
import Q484.SignedFull.DirectPsiChartBound
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal Q484.Height.MarkedProjection MvPolynomial
open scoped Classical
noncomputable section
variable {F I J : Type} [Field F]
theorem psiInitial_degree (a : ChosenGenerator I J) :
    PsiLayerDegree (psiInitial a : PsiSeries I J F) 2 1 := by
  intro h t
  rw [psiInitial, PowerSeries.coeff_C]
  split
  · subst h
    rw [coeff_C]
    split <;> simp
  · simp
theorem psiSubstitution_degree (row col : J → I)
    (W : I → Fin 3 → PsiSeries I J F)
    (tor : J → Bool → PsiSeries I J F)
    (hw : ∀ i r, PsiLayerDegree (W i r) 2 1)
    (ht : ∀ j b, PsiLayerDegree (tor j b) 2 0)
    (g : PsiGenerator I J) :
    PsiLayerDegree (psiSubstitution row col W tor g) 2 1 := by
  rcases g with ((u | (⟨i|i,r⟩ | ⟨j,b⟩)) | j)
  · exact psiInitial_degree _
  · exact hw i r
  · exact psiInitial_degree _
  · exact (psiInitial_degree _).mul (ht j b)
  · exact psiInverse_degree _ (hw (row j) 1)
theorem psiTotal_degree {K : PsiAxis I → Type} (e : Sigma K ≃ J) (row col : J → I)
    (W : I → Fin 3 → PsiSeries I J F)
    (tor : J → Bool → PsiSeries I J F)
    (hw : ∀ i r, PsiLayerDegree (W i r) 2 1)
    (ht : ∀ j b, PsiLayerDegree (tor j b) 2 0)
    (p : MvPolynomial (Unit × P K) F) :
    PsiLayerDegree (psiTotal row col W tor (psiChartPoly e p)) 2 p.totalDegree := by
  have hc (r : F) : PsiLayerDegree
      (PowerSeries.C (C (C r)) : PsiSeries I J F) 2 0 := by
    intro h t
    rw [PowerSeries.coeff_C]
    split
    · rw [coeff_C]
      split <;> simp
    · simp
  refine (PsiLayerDegree.eval₂Hom ((PowerSeries.C.comp C).comp C) _
    (psiChartPoly e p) hc (psiSubstitution_degree row col W tor hw ht)).mono ?_
  simpa using psiChartPoly_degree e p
#print axioms psiTotal_degree
end
end Q484.Signed.Direct

