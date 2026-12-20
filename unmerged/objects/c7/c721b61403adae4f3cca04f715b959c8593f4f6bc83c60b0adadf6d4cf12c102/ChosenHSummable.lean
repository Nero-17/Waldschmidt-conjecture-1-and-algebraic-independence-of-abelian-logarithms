import Q484.HeightFull.ChosenActualCorrection
import Q484.HeightFull.ChosenTotalHBounds
import Q484.HeightFull.ChosenKernelBase
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.HeightDisk Q484.Crystal MvPolynomial
noncomputable section
variable {I J F K : Type} [Field F] [CharZero F] [NormedField K] [CharZero K] {d : ℕ}
    [CompleteSpace K] [IsUltrametricDist K]
    (x : ChosenGenerator I J → F) (σ : F →+* K) (n : ℕ) (g₂ : F)
    (u : Fin d → Col I J → K) (z : MarkParam I J → K) (c : I → F)
    (row col : J → I) (j : J)
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1800000

theorem chosenHSummable (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (b : ℕ) (w : Fin 3 → MvPowerSeries (Fin d) K)
    (hc : ∀ i m, ‖σ ((psiHKernel g₂ i).coeff m)‖ ≤ ((p:ℝ)^(b+1))^(i+1))
    (hq : ‖z (.inl (.inl (col j,0)))‖ ≤ ((p:ℝ)^(b+15))⁻¹)
    (hx : ‖σ (x (.inl ()))‖ ≤ 1)
    (hg : ‖(n:K) * z (.inl (.inr j))‖ ≤ ((p:ℝ)^6)⁻¹) :
    let φ := chosenActualMap x σ n g₂ u z c
    let W := directPsiShift (J:=J) n g₂ (row j)
    (∀ s, chosenTotalSums (PowerSeries.map φ (W s)) (w s)) →
    (∀ s h, ‖MvPowerSeries.constantCoeff (PowerSeries.coeff h (PowerSeries.map φ (W s)))‖ ≤ (p:ℝ)^6) →
    ∀ k, Summable (fun m : ℕ => MvPowerSeries.coeff k
      (MvPowerSeries.C (z (.inl (.inl (col j,0)))) ^ (m+1) *
       eval₂Hom (MvPowerSeries.C.comp σ) w (psiHKernel g₂ m))) := by
  intro φ W hw hW
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 := zero_lt_one.trans hp1
  have hq6 := hq.trans ((inv_le_inv₀ (by positivity) (by positivity : 0 < (p:ℝ)^6)).mpr
    (pow_le_pow_right₀ hp1.le (show 6 ≤ b+15 by omega)))
  have small : ‖z (.inl (.inl (col j,0)))‖*(p:ℝ)^(b+1)*((p:ℝ)^6)^2 ≤ ((p:ℝ)^2)⁻¹ := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq (by positivity))
      (by positivity)).trans (le_of_eq ?_)
    rw [pow_add,pow_add]
    field_simp
  have hl : ‖MvPowerSeries.constantCoeff (chosenTorusLinear φ n j)‖ ≤ ((p:ℝ)^2)⁻¹ := by
    unfold chosenTorusLinear φ
    rw [map_mul (chosenActualMap x σ n g₂ u z c),map_mul C,map_mul (chosenActualMap x σ n g₂ u z c),chosenActualMap_C,chosenActualMap_X,chosenActualMap_log,
      map_mul,map_mul,chosenPowerChart_origin]
    simp only [MvPowerSeries.constantCoeff_C,Function.comp_apply,map_natCast]
    rw [mul_right_comm,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hx).trans
      (hg.trans (by rw [inv_le_inv₀ (by positivity) (by positivity)]; exact pow_le_pow_right₀ hp1.le (by decide)))
  have hrm : (p:ℝ)*((p:ℝ)^2)⁻¹ < 1 := by
    rw [← div_eq_mul_inv,div_lt_one (by positivity),pow_two]
    exact lt_mul_self hp1
  obtain ⟨bound,h0⟩ := chosenTotalHBounds φ σ g₂ n W col j w hw _
    (chosenActualMap_log x σ n g₂ u z c _) (chosenActualMap_C x σ n g₂ u z c)
    (one_le_pow₀ hp1.le) (one_le_pow₀ hp1.le) (by positivity)
    (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp1 (by decide))) hc hW small hl
  have hr (k) (i : ℕ) := (chosenTotalSums.C (φ (X (.inl (.inl (col j,0)))) ^ (i+1))).mul
    (chosenTotalSums.eval φ (C.comp C) W w hw (psiHKernel g₂ i)) k
  have hs (k) : Summable (fun ij : ℕ × ℕ => MvPowerSeries.coeff k
      (PowerSeries.coeff ij.2 (chosenHRow φ g₂ W (col j) ij.1))) := by
    obtain ⟨b,hb,h⟩ := bound k
    exact chosenTotalRows _ (fun i => (hr k i).summable) b hb h
  intro k
  have he := ((hs k).hasSum.prod_fiberwise (hr k)).summable
  have hf : φ.comp (C.comp C) = MvPowerSeries.C.comp σ := by
    apply RingHom.ext
    exact chosenActualMap_C x σ n g₂ u z c
  rw [hf] at he
  simpa only [φ,chosenActualMap_log] using he
#print axioms chosenHSummable
end
end Q484.Signed.Direct

