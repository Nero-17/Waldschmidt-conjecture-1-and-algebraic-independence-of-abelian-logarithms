import Q484.HeightFull.ChosenActualCorrection
import Q484.HeightFull.ChosenActualMove
import Q484.HeightFull.ChosenTotalChartSum
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Height.MarkedProjection Q484.Crystal MvPolynomial
noncomputable section
variable {I J F K : Type} [Field F] [CharZero F] [NormedField K] [CharZero K] {d : ℕ}
    [CompleteSpace K] [IsUltrametricDist K]
    (x : ChosenGenerator I J → F) (σ : F →+* K) (n : ℕ) (g₂ : F)
    (u : Fin d → Col I J → K) (z : MarkParam I J → K) (c : I → F)
    (row col : J → I) (S : PowerSeries F) (y : I → Fin 3 → K)
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1500000

def chosenActualReceived : PsiGenerator I J → MvPowerSeries (Fin d) K :=
  let w := chosenActualMoving σ n g₂ u z y
  psiReceived (chosenActualMap x σ n g₂ u z c) w
    (fun j sign => chosenActualCorrection x σ n g₂ u z c col j S sign (w (row j)))
    (fun j => (w (row j) 1 - MvPowerSeries.C (σ (c (col j)))⁻¹)⁻¹)

variable [Fintype I] [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    [Nonempty (MarkParam I J)]

theorem chosenActualChartSum (e : Fin d ≃ Col I J) {L : PsiAxis I → Type} (axis : Sigma L ≃ J)
    {A : ℝ} (ha : 0 < A) (hc : ∀ i, ‖σ (c i)‖ * A < 1 ∧ σ (c i) ≠ 0) :
    let v := fun j s => shearMatrix row col z s (e j)
    let φ := chosenActualMap x σ n g₂ v z c
    let w := chosenActualMoving σ n g₂ v z y
    (∀ i s, chosenTotalSums (PowerSeries.map φ (directPsiShift n g₂ i s)) (w i s)) →
    (∀ i h, ‖MvPowerSeries.constantCoeff (PowerSeries.coeff h
      (PowerSeries.map φ (directPsiShift n g₂ i 1)))‖ ≤ A) →
    (∀ j sign, chosenTotalSums (PowerSeries.map φ (psiCorrection g₂ n row col S j sign))
      (chosenActualCorrection x σ n g₂ v z c col j S sign (w (row j)))) →
    ∀ (p : MvPolynomial (Unit × P L) F) (k : Fin d → ℕ),
      let T := psiChartSeries g₂ n row col S axis p
      HasSum (fun h => eval₂Hom σ z ((chosenPsiSeries e row col (chosenGeneratorField (n:F) g₂)
        x (chosenTotalTerms T) (chosenTotalCoeff T) chosenTotalIndex k).layer c h))
        (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k)
          (eval₂Hom (MvPowerSeries.C.comp σ) (chosenActualReceived x σ n g₂ v z c row col S y)
            (psiChartPoly axis p))) := by
  intro v φ w hw hW ht p k T
  have he : (MvPowerSeries.C : K →+* MvPowerSeries (Fin d) K).comp σ = φ.comp (C.comp C) := by
    apply RingHom.ext
    intro a
    exact (chosenActualMap_C x σ n g₂ v z c a).symm
  rw [he]
  exact chosenTotalChartSum e row col n g₂ x c σ z S axis w
    (fun j sign => chosenActualCorrection x σ n g₂ v z c col j S sign (w (row j)))
    (fun j => (w (row j) 1 - MvPowerSeries.C (σ (c (col j)))⁻¹)⁻¹)
    hw ht (fun j => chosenActualInverse x σ n g₂ v z c row col j _ ha
      (hc (col j)).1 (hc (col j)).2 (hw _ _) (hW _)) p k
#print axioms chosenActualChartSum
end
end Q484.Signed.Direct
