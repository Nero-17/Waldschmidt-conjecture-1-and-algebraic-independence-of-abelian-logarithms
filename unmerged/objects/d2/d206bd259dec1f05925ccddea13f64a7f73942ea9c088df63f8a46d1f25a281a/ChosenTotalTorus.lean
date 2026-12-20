import Q484.HeightFull.ChosenTotalH
import Q484.HeightFull.ChosenTotalFactorial
import Q484.HeightFull.ChosenTotalExp
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal MvPolynomial
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true
variable {I J F : Type} [Field F] [CharZero F] {d : ℕ}
    {K : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
    (φ : MvPolynomial (MarkParam I J) (MvPolynomial (ChosenGenerator I J) F) →+*
      MvPowerSeries (Fin d) K)
    (g₂ : F) (n₀ : ℕ) (W : Fin 3 → ChosenTotalSeries I J (ChosenGenerator I J) F)
    (col : J → I) (j : J)

def chosenTorusLinear :=
  φ (C (C (n₀ : F) * X (.inl ())) * X (.inl (.inr j)))

theorem chosenTotalTorusExponent (a : MvPowerSeries (Fin d) K)
    (h : chosenTotalSums (PowerSeries.map φ (psiHExponent g₂ W (col j))) a) :
    chosenTotalSums (PowerSeries.map φ (psiTorusExponent g₂ n₀ W col j))
      (chosenTorusLinear φ n₀ j + a) := by
  rw [psiTorusExponent,map_add,map_mul,PowerSeries.map_C,PowerSeries.map_X]
  refine chosenTotalSums.add ?_ h
  intro k
  have hz := hasSum_single
    (f := fun i => MvPowerSeries.coeff k (PowerSeries.coeff i
      (PowerSeries.C (chosenTorusLinear φ n₀ j) * PowerSeries.X))) 1
    (fun i hi => by simp [PowerSeries.coeff_C_mul,PowerSeries.coeff_X,hi])

  rw [PowerSeries.coeff_C_mul,PowerSeries.coeff_X,if_pos rfl,mul_one] at hz
  exact hz

theorem chosenTotalTorus (a b : MvPowerSeries (Fin d) K) (sign : Bool)
    (h : chosenTotalSums (PowerSeries.map φ (psiHExponent g₂ W (col j))) a)
    (hφ : ∀ i : ℕ, φ (C (C ((i.factorial : F)⁻¹))) = MvPowerSeries.C ((i.factorial : K)⁻¹))
    {M r : ℝ} (hm : 0 < M)
    (h0 : ∀ i, ‖MvPowerSeries.constantCoeff (PowerSeries.coeff i
      (PowerSeries.map φ (psiTorusExponent g₂ n₀ W col j)))‖ ≤ M)
    (hr : 0 ≤ r) (hrm : r*M < 1) (hf : ∀ i : ℕ, ‖((i.factorial : K)⁻¹)‖ ≤ r^i)
    (ha : ∀ k, HasSum (fun i : ℕ => ((i.factorial : K)⁻¹) * MvPowerSeries.coeff k
      ((if sign then chosenTorusLinear φ n₀ j + a else -(chosenTorusLinear φ n₀ j + a))^i))
      (MvPowerSeries.coeff k b)) :
    chosenTotalSums (PowerSeries.map φ (psiTorusExp g₂ n₀ W col j sign)) b := by
  have hp := chosenTotalTorusExponent φ g₂ n₀ W col j a h
  unfold psiTorusExp
  refine chosenTotalExp φ _ (by cases sign <;> simp) _ b ?_ hφ ?_ ha
  · cases sign
    · intro k
      simpa only [Bool.false_eq_true,if_false,map_neg] using (hp k).neg
    · exact hp
  · cases sign
    · have hneg : chosenTotalSums (PowerSeries.map φ (-psiTorusExponent g₂ n₀ W col j))
          (-(chosenTorusLinear φ n₀ j + a)) := by
        intro k
        simpa only [map_neg] using (hp k).neg
      exact hneg.factorial hm (fun i => by simpa only [map_neg,norm_neg] using h0 i) hr hrm hf
    · exact hp.factorial hm h0 hr hrm hf

#print axioms chosenTotalTorus
end
end Q484.Signed.Direct

