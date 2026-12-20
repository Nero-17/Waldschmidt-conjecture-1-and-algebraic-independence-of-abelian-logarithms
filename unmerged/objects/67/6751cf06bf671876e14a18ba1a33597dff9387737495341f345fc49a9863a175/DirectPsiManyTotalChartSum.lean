import Q484.SignedFull.DirectPsiManyPowerSum
import Q484.HeightFull.ChosenTotalChart
import Q484.HeightFull.ChosenManyPsiSeries
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Height.MarkedProjection Q484.Crystal MvPolynomial
noncomputable section
variable {I J F : Type} [Field F] [CharZero F] {d : ℕ}
    {L : Type} [NormedField L] [CompleteSpace L] [IsUltrametricDist L]
    (φ : MvPolynomial (MarkParam I J) (MvPolynomial (ChosenGenerator I J) F) →+*
      MvPowerSeries (Fin d) L)
    (g₂ : I → F) (n₀ : ℕ) (row col : J → I) (u : I → PowerSeries F)
    {K : PsiAxis I → Type} (e : Sigma K ≃ J)
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

theorem psiManyChartSeries_sums (w : I → Fin 3 → MvPowerSeries (Fin d) L)
    (t : J → Bool → MvPowerSeries (Fin d) L)
    (r : J → MvPowerSeries (Fin d) L)
    (hw : ∀ i s, chosenTotalSums (PowerSeries.map φ (directPsiShift n₀ (g₂ i) i s)) (w i s))
    (ht : ∀ j b, chosenTotalSums (PowerSeries.map φ (psiCorrection (g₂ (row j)) n₀ row col (u (row j)) j b)) (t j b))
    (hr : ∀ j, chosenTotalSums (PowerSeries.map φ
      (psiInverse (.inr (col j)) (directPsiShift n₀ (g₂ (row j)) (row j) 1))) (r j))
    (p : MvPolynomial (Unit × P K) F) :
    chosenTotalSums (PowerSeries.map φ (psiManyChartSeries g₂ n₀ row col u e p))
      (eval₂Hom (φ.comp (C.comp C)) (psiReceived φ w t r) (psiChartPoly e p)) := by
  refine chosenTotalSums.eval φ (C.comp C)
    (psiSubstitution row col (fun i => directPsiShift n₀ (g₂ i) i) (fun j => psiCorrection (g₂ (row j)) n₀ row col (u (row j)) j))
    (psiReceived φ w t r) ?_ (psiChartPoly e p)
  have hi (g : ChosenGenerator I J) :
      chosenTotalSums (PowerSeries.map φ (psiInitial g)) (φ (C (X g))) := by
    rw [psiInitial,PowerSeries.map_C]
    exact chosenTotalSums.C _
  rintro ((a | (⟨i|i,s⟩ | ⟨j,b⟩)) | j)
  · exact hi _
  · exact hw i s
  · exact hi _
  · rw [psiSubstitution,map_mul]
    exact (hi _).mul (ht j b)
  · exact hr j

#print axioms psiManyChartSeries_sums
end
end Q484.Signed.Direct

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Height.MarkedProjection Q484.Crystal MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true
variable {I J F : Type} [Field F] [CharZero F] {d : ℕ}
    {L : Type} [NormedField L] [CompleteSpace L] [IsUltrametricDist L] [CharZero L]
    [Fintype I] [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    [Nonempty (MarkParam I J)]

theorem chosenManyTotalChartSum (e : Fin d ≃ Col I J) (row col : J → I)
    (n₀ : ℕ) (g₂ : PsiAxis I → F) (x : ChosenGenerator I J → F)
    (c : I → F) (φ : F →+* L) (z : MarkParam I J → L)
    (u : I → PowerSeries F) {K : PsiAxis I → Type} (axis : Sigma K ≃ J)
    (w : I → Fin 3 → MvPowerSeries (Fin d) L)
    (t : J → Bool → MvPowerSeries (Fin d) L)
    (r : J → MvPowerSeries (Fin d) L) :
    let b := chosenManyPowerChart (φ ∘ x) (φ (n₀:F)) (φ ∘ g₂) (fun i s => shearMatrix row col z s (e i))
    let ψ := (aeval b).toRingHom.comp ((MvPolynomial.map (eval₂Hom φ z)).comp (chosenTotalMap c))
    (∀ i s, chosenTotalSums (PowerSeries.map ψ (directPsiShift n₀ (g₂ (.inl i)) i s)) (w i s)) →
    (∀ j b, chosenTotalSums (PowerSeries.map ψ (psiCorrection (g₂ (.inl (row j))) n₀ row col (u (row j)) j b)) (t j b)) →
    (∀ j, chosenTotalSums (PowerSeries.map ψ
      (psiInverse (.inr (col j)) (directPsiShift n₀ (g₂ (.inl (row j))) (row j) 1))) (r j)) →
    ∀ (p : MvPolynomial (Unit × P K) F) (k : Fin d → ℕ),
      let T := psiManyChartSeries (fun i => g₂ (.inl i)) n₀ row col u axis p
      HasSum (fun h => eval₂Hom φ z ((chosenPsiSeries e row col (chosenManyGeneratorField (n₀:F) g₂)
        x (chosenTotalTerms T) (chosenTotalCoeff T) chosenTotalIndex k).layer c h))
        (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k)
          (eval₂Hom (ψ.comp (C.comp C)) (psiReceived ψ w t r) (psiChartPoly axis p))) := by
  intro b ψ hw ht hr p k T
  exact chosenManyPowerSum e row col (n₀:F) g₂ x T (psiManyChartSeries_hom (fun i => g₂ (.inl i)) n₀ row col u axis p)
    c k φ z _ (psiManyChartSeries_sums ψ (fun i => g₂ (.inl i)) n₀ row col u axis w t r hw ht hr p)
#print axioms chosenManyTotalChartSum
end
end Q484.Signed.Direct

