import Q484.SignedFull.DirectPsiInverseCut
import Q484.SignedFull.DirectPsiInverseValue

namespace Q484.Signed.Direct
open MvPolynomial Q484.HeightGrid
variable {F I J A K : Type} [Field F] [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

private theorem psiTail {gain P D : ℝ} (hg : 0 < gain) (hp : 0 ≤ P) (hd : 0 ≤ D)
    (hD : D ≤ (2:ℝ)^P) (a : ℕ → K) (z : K)
    (hw : ∀ h, ‖a h‖ ≤ D*((2:ℝ)^(-gain))^h) (hv : HasSum a z) :
    ‖z - ∑ h ∈ Finset.range (seriesCutOrder gain P + 1), a h‖ ≤ (2:ℝ)^(-40*P) := by
  let f : ℕ → MvPolynomial Unit K := fun h => C (a h)
  let ev := eval (fun _ : Unit => (0 : K))
  have he (h : ℕ) : ev (f h) = a h := by simp [ev,f]
  have h₁ : ∀ h, ‖ev (f h)‖ ≤ D*((2:ℝ)^(-gain))^h := fun h => by rw [he]; exact hw h
  have h₂ : HasSum (fun h => ev (f h)) z := by simp_rw [he]; exact hv
  have hr : 0 ≤ (2:ℝ)^(-gain) := by positivity
  have h₃ := (jetCut_error IsUltrametricDist.norm_add_le_max f ev (seriesCutOrder gain P)
    D ((2:ℝ)^(-gain)) hd hr (gainRatio_lt_one hg).le h₁ z h₂).1
  simp only [jetCut,map_sum,he] at h₃
  exact h₃.trans ((mul_le_mul_of_nonneg_right hD (pow_nonneg hr _)).trans
    (seriesCutBudget hg hp le_rfl hr le_rfl))
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency true in
theorem psiInverse_budget [Nonempty (MarkParam I J)] (i : I)
    (Z : ChosenTotalSeries I J A F) (hz : ∀ h, (PowerSeries.coeff h Z).IsHomogeneous h)
    (c : I → F) (φ : MvPolynomial A (MvPolynomial (MarkParam I J) F) →+* K)
    {gain P M D : ℝ} (hg : 0 < gain) (hp : 0 ≤ P) (hm : 0 ≤ M) (hd : 0 ≤ D)
    (hD : D ≤ (2:ℝ)^P) (hM : D*M ≤ 1) (z : K) :
    let σ := φ.comp (chosenTotalMap c)
    let t : MvPolynomial (MarkParam I J) (MvPolynomial A F) := X (.inr i)
    let Q := psiInverse (.inr i) Z
    σ t ≠ 0 → ‖σ t‖ ≤ D*(2:ℝ)^(-gain) →
    (∀ h, ‖σ (PowerSeries.coeff h Z)‖ ≤ M*((2:ℝ)^(-gain))^h) →
    HasSum (fun h => σ (PowerSeries.coeff h Z)) z →
    ‖(z - (σ t)⁻¹)⁻¹ - φ (chosenPsiCut (chosenTotalTerms Q) (chosenTotalCoeff Q)
      chosenTotalIndex c (seriesCutOrder gain P))‖ ≤ (2:ℝ)^(-40*P) := by
  intro σ t Q hc0 hc hZ hs
  have hw := psiInverse_coeff_norm (.inr i) Z σ hm hd (by positivity : 0 ≤ (2:ℝ)^(-gain)) hc hM hZ
  have hv := psiInverse_value (.inr i) Z σ hm hd (by positivity : 0 ≤ (2:ℝ)^(-gain)) (gainRatio_lt_one hg) hc hM hZ hc0 hs
  rw [chosenTotalCut Q (psiInverse_homogeneous _ Z hz),map_sum]
  exact psiTail hg hp hd hD (fun h => σ (PowerSeries.coeff h Q)) _ hw hv

#print axioms psiInverse_budget
end Q484.Signed.Direct
