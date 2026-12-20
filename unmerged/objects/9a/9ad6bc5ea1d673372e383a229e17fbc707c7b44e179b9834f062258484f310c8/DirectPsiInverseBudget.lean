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
theorem psiInverse_budget {V R : Type} [CommRing R] (i : V)
    (Z : PowerSeries (MvPolynomial V R)) (σ : MvPolynomial V R →+* K)
    {gain P M D : ℝ} (hg : 0 < gain) (hp : 0 ≤ P) (hm : 0 ≤ M) (hd : 0 ≤ D)
    (hD : D ≤ (2:ℝ)^P) (hM : D*M ≤ 1) (z : K)
    (hc0 : σ (X i) ≠ 0) (hc : ‖σ (X i)‖ ≤ D*(2:ℝ)^(-gain))
    (hZ : ∀ h, ‖σ (PowerSeries.coeff h Z)‖ ≤ M*((2:ℝ)^(-gain))^h)
    (hs : HasSum (fun h => σ (PowerSeries.coeff h Z)) z) :
    ‖(z - (σ (X i))⁻¹)⁻¹ - ∑ h ∈ Finset.range (seriesCutOrder gain P + 1),
      σ (PowerSeries.coeff h (psiInverse i Z))‖ ≤ (2:ℝ)^(-40*P) := by
  have hr : 0 ≤ (2:ℝ)^(-gain) := by positivity
  apply psiTail hg hp hd hD
  · exact psiInverse_coeff_norm i Z σ hm hd hr hc hM hZ
  · exact psiInverse_value i Z σ hm hd hr (gainRatio_lt_one hg) hc hM hZ hc0 hs

#print axioms psiInverse_budget
end Q484.Signed.Direct
