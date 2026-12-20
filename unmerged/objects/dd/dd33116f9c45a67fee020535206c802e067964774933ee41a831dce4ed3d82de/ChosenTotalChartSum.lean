import Q484.HeightFull.ChosenTotalChart
import Q484.HeightFull.ChosenPowerSum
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

theorem chosenTotalChartSum (e : Fin d ≃ Col I J) (row col : J → I)
    (n₀ : ℕ) (g₂ : F) (x : ChosenGenerator I J → F)
    (c : I → F) (φ : F →+* L) (z : MarkParam I J → L)
    (u : PowerSeries F) {K : PsiAxis I → Type} (axis : Sigma K ≃ J)
    (w : I → Fin 3 → MvPowerSeries (Fin d) L)
    (t : J → Bool → MvPowerSeries (Fin d) L)
    (r : J → MvPowerSeries (Fin d) L) :
    let b := chosenPowerChart (φ ∘ x) (φ (n₀:F)) (φ g₂) (fun i s => shearMatrix row col z s (e i))
    let ψ := (aeval b).toRingHom.comp ((MvPolynomial.map (eval₂Hom φ z)).comp (chosenTotalMap c))
    (∀ i s, chosenTotalSums (PowerSeries.map ψ (directPsiShift n₀ g₂ i s)) (w i s)) →
    (∀ j b, chosenTotalSums (PowerSeries.map ψ (psiCorrection g₂ n₀ row col u j b)) (t j b)) →
    (∀ j, chosenTotalSums (PowerSeries.map ψ
      (psiInverse (.inr (col j)) (directPsiShift n₀ g₂ (row j) 1))) (r j)) →
    ∀ (p : MvPolynomial (Unit × P K) F) (k : Fin d → ℕ),
      let T := psiChartSeries g₂ n₀ row col u axis p
      HasSum (fun h => eval₂Hom φ z ((chosenPsiSeries e row col (chosenGeneratorField (n₀:F) g₂)
        x (chosenTotalTerms T) (chosenTotalCoeff T) chosenTotalIndex k).layer c h))
        (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k)
          (eval₂Hom (ψ.comp (C.comp C)) (psiReceived ψ w t r) (psiChartPoly axis p))) := by
  intro b ψ hw ht hr p k T
  exact chosenPowerSum e row col (n₀:F) g₂ x T (psiChartSeries_hom g₂ n₀ row col u axis p)
    c k φ z _ (psiChartSeries_sums ψ g₂ n₀ row col u axis w t r hw ht hr p)
#print axioms chosenTotalChartSum
end
end Q484.Signed.Direct
