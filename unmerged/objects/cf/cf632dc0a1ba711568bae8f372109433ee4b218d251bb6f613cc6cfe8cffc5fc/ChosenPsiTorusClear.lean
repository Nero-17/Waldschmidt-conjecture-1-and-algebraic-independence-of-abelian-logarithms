import Q484.HeightFull.ChosenPsiHClear
import Q484.HeightFull.ChosenPsiExpClear
import Q484.SignedFull.DirectPsiChartSeries
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal MvPolynomial
noncomputable section
variable {I J F : Type} [Field F] [CharZero F] {b : ℕ}

theorem psiTorusExp_clear (g₂ : F) (n₀ : ℕ)
    (W : Fin 3 → ChosenTotalSeries I J (ChosenGenerator I J) F)
    (col : J → I) (j : J) (sign : Bool)
    (hw : ∀ i, psiJetClear (psiChartRing I J F) b 1 (W i))
    (hk : ∀ k m, IsIntegral ℤ (((b:F)^(k+1)*((k+1).factorial:F))*(psiHKernel g₂ k).coeff m)) :
    psiJetClear (psiChartRing I J F) b 2 (psiTorusExp g₂ n₀ W col j sign) := by
  have he : psiJetClear (psiChartRing I J F) b 1 (psiTorusExponent g₂ n₀ W col j) := by
    refine psiJetClear.add (psiJetClear.mul (psiJetClear.C ?_) (psiJetClear.X _ _ _))
      (psiHExponent_clear g₂ W (col j) hw hk)
    refine Subring.mul_mem _ (psiCoeffRing_C ?_) (psiCoeffRing_X _ _)
    exact Subring.mul_mem _ (psiCoeffRing_C (psiNatMem (integralClosure ℤ F).toSubring n₀)) (psiCoeffRing_X _ _)
  unfold psiTorusExp
  split
  · exact psiExp_clear (psiTorusExponent_zero g₂ n₀ W col j) he
  · exact psiExp_clear (by simp) he.neg

theorem psiSubstitution_clear {d : ℕ} (row col : J → I)
    (W : I → Fin 3 → PsiSeries I J F) (tor : J → Bool → PsiSeries I J F)
    (hw : ∀ i r, psiJetClear (psiChartRing I J F) b d (W i r))
    (ht : ∀ j s, psiJetClear (psiChartRing I J F) b d (tor j s))
    (g : PsiGenerator I J) :
    psiJetClear (psiChartRing I J F) b d (psiSubstitution row col W tor g) := by
  have init (a : ChosenGenerator I J) :
      psiJetClear (psiChartRing I J F) b d (psiInitial a) :=
    psiJetClear.C (psiCoeffRing_C (psiCoeffRing_X _ _))
  rcases g with ((u | (⟨i|i,r⟩ | ⟨j,s⟩)) | j)
  · exact init _
  · exact hw i r
  · exact init _
  · exact (init _).mul (ht j s)
  · exact psiInverse_clear _ (psiCoeffRing_X _ _) (hw (row j) 1)

#print axioms psiTorusExp_clear
#print axioms psiSubstitution_clear
end
end Q484.Signed.Direct
