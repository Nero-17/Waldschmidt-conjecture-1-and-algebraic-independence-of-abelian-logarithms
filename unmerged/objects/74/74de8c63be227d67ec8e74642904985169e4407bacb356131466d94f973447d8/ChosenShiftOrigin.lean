import Q484.HeightFull.ChosenPointShift
import Q484.SignedFull.DirectPsiShift
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.HeightDisk MvPolynomial
variable {I J F K : Type} [Field F] [CharZero F] [NormedField K] [CharZero K] {d : ℕ}
set_option maxHeartbeats 800000

theorem chosenShiftOrigin (φ : MvPolynomial (MarkParam I J) (MvPolynomial (ChosenGenerator I J) F) →+*
      MvPowerSeries (Fin d) K) (n : ℕ) (g₂ : F) (i : I) (r : Fin 3) (h : ℕ)
    (x : ℕ → K) (v t : K)
    (hx : MvPowerSeries.constantCoeff (φ (C (directPsiDeriv g₂ i r h))) = x h)
    (hv : MvPowerSeries.constantCoeff (φ (C (C (n:F) * X (.inl ())) * X (.inl (.inl (i,0))))) = v)
    (ht : MvPowerSeries.constantCoeff (φ (C (C (n:F) * X (.inl ())) * X (.inl (.inl (i,1))))) = t) :
    MvPowerSeries.constantCoeff (PowerSeries.coeff h (PowerSeries.map φ (directPsiShift n g₂ i r))) =
      x h / (h.factorial : K) * v^h + if h = 1 ∧ r = 0 then t else 0 := by
  let f := MvPowerSeries.constantCoeff.comp (φ.comp (C.comp C))
  have hf : MvPowerSeries.constantCoeff (φ (C (C ((h.factorial : F)⁻¹)))) =
      (h.factorial : K)⁻¹ := by
    change f _ = _
    rw [map_inv₀,map_natCast]
  rw [PowerSeries.coeff_map,directPsiShift,PowerSeries.coeff_mk,map_add,map_add]
  congr 1
  · rw [map_mul,map_mul,map_mul,map_mul,map_mul,map_mul,map_mul,map_mul,hx,hf,← hv]
    simp only [map_mul,map_pow,div_eq_mul_inv]
    ring
  · split
    · exact ht
    · simp

theorem chosenShiftBound (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {x : ℕ → K} {v : K} {a : ℕ}
    (hx : ∀ h, ‖x h‖ ≤ ((p:ℝ)^3)^(h+a)) (hv : ‖v‖ ≤ ((p:ℝ)^6)⁻¹) (h : ℕ) :
    ‖x h / (h.factorial : K) * v^h‖ ≤ ((p:ℝ)^3)^a := by
  have h1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have h0 := zero_lt_one.trans h1
  rw [norm_mul,norm_div,norm_pow]
  refine (mul_le_mul ((div_le_div_of_nonneg_right (hx h) (norm_nonneg _)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (hJet_factorial p K h))) (pow_le_pow_left₀ (norm_nonneg _) hv h) (by positivity) (by positivity)).trans ?_
  rw [pow_add,mul_comm,div_eq_mul_inv,inv_pow (p:ℝ) h,inv_inv]
  calc
    _ = ((p:ℝ)^3)^a * ((p:ℝ)^4 / (p:ℝ)^6)^h := by rw [div_pow,div_eq_mul_inv,inv_pow,show (p:ℝ)^4 = (p:ℝ)^3*p by ring,mul_pow]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity)
      ((div_le_one (by positivity)).mpr (pow_le_pow_right₀ h1.le (by decide))))
#print axioms chosenShiftOrigin
#print axioms chosenShiftBound
end Q484.Signed.Direct



