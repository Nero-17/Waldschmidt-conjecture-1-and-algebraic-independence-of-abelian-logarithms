import Q484.HeightFull.ChosenPsiDoubleClear
import Q484.HeightFull.ChosenPsiIntegralRing
import Q484.HeightFull.ChosenTotalIndex
import Q484.HeightFull.ChosenIdealClear
import Q484.SignedFull.DirectPsiTotal
import Q484.Readout.ChartJetCost

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Smooth Q484.Readout MvPolynomial NumberField
variable {I J F : Type} [Field F] [NumberField F]

theorem psiResult_double {D : Ideal (𝓞 F)} (b d cut : ℕ) (T : PsiSeries I J F)
    (ht : ∀ a : 𝓞 F, a ∈ D → psiDoubleClear
      (psiCoeffRing (MarkParam I J) (psiCoeffRing (ChosenGenerator I J)
        (integralClosure ℤ F).toSubring)) b d (PowerSeries.C (C (C (a:F))) * T))
    {h : ℕ} (hh : h ≤ cut) (t : MarkParam I J →₀ ℕ) :
    gridIdealClear (D * Ideal.span {((b^cut * (2*cut).factorial^d : ℕ) : 𝓞 F)})
      (chosenTotalCoeff T h t) := by
  intro m x hx
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro a ha y hy
    have hm := ht a ha h t m
    have hc : (b : MvPolynomial (MarkParam I J) (MvPolynomial (ChosenGenerator I J) F))^h *
        ((2*h).factorial : MvPolynomial (MarkParam I J) (MvPolynomial (ChosenGenerator I J) F))^d =
        C (C ((b^h*(2*h).factorial^d : ℕ) : F)) := by simp
    rw [hc, PowerSeries.coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_C_mul] at hm
    obtain ⟨r,hr⟩ : b^h*(2*h).factorial^d ∣ b^cut*(2*cut).factorial^d :=
      Nat.mul_dvd_mul (pow_dvd_pow b hh) (pow_dvd_pow_of_dvd (Nat.factorial_dvd_factorial (Nat.mul_le_mul_left 2 hh)) d)
    have hc' : ((b^cut*(2*cut).factorial^d : ℕ) : F) *
        ((a:F) * (chosenTotalCoeff T h t).coeff m) ∈ (integralClosure ℤ F).toSubring := by
      rw [hr,Nat.cast_mul,mul_comm _ (r:F),mul_assoc]
      exact (integralClosure ℤ F).toSubring.mul_mem
        (show IsIntegral ℤ (r:F) from isIntegral_natCast r) hm
    obtain ⟨z,hz⟩ := idealClears_natCast hc' y hy
    refine ⟨z,?_⟩
    rw [map_mul,← hz]
    change (a:F) * (y:F) * _ = (y:F) * ((a:F) * _)
    ac_rfl
  · intro r s hr hs
    obtain ⟨a,ha⟩ := hr
    obtain ⟨b,hb⟩ := hs
    exact ⟨a+b, by rw [map_add, add_mul, ha, hb, map_add]⟩

theorem psiResult_double_cost {D : Ideal (𝓞 F)} (hD : D ≠ ⊥) {b : ℕ} (hb : 0 < b) (d cut : ℕ) :
    let den := D * Ideal.span {((b^cut * (2*cut).factorial^d : ℕ) : 𝓞 F)}
    den ≠ ⊥ ∧ normalizedLogNorm den = normalizedLogNorm D +
      ((cut:ℝ) * Real.log (b:ℝ) + (d:ℝ) * Real.log ((2*cut).factorial:ℝ)) := by
  have hn := Nat.mul_pos (pow_pos hb cut) (pow_pos (Nat.factorial_pos (2*cut)) d)
  letI : NeZero (b^cut * (2*cut).factorial^d) := ⟨hn.ne'⟩
  refine ⟨mul_ne_zero hD (natCast_span_ne_bot hn),?_⟩
  rw [chartGridDen_logNorm hD,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]

#print axioms psiResult_double
#print axioms psiResult_double_cost
end Q484.Signed.Direct



