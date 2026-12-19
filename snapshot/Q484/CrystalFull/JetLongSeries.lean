import Q484.CrystalFull.JetIntegralSeries
import Q484.Crystal.SeriesEvaluation

namespace Q484.CrystalFull
open PowerSeries
variable {R K : Type*} [CommRing R] [NormedField K] [CharZero K] [CompleteSpace K]

noncomputable def jetLongNumerator (a₁ a₃ b₂ x y d : PowerSeries R) :
    Fin 3 → PowerSeries R :=
  ![12*x+b₂,12*(2*y+a₁*x+a₃),12*d+6*a₁]

noncomputable def jetLongSeries (ι : R →+* K) (s : PowerSeries R) :=
  PowerSeries.map ι s * C (12:K)⁻¹

theorem jetLong_bound (ι : R →+* K) (hι : ∀ a, ‖ι a‖ ≤ 1)
    {ρ : ℝ} (hr : 0 < ρ) (hr' : ρ ≤ 1) (s : PowerSeries R) :
    JetSeriesBound ρ ‖(12:K)⁻¹‖ (jetLongSeries ι s) := by
  simpa only [one_mul,jetLongSeries] using jetSeries_scale _ (12:K)⁻¹ (jetSeries_integral ι hι hr hr' s)

theorem jetLong_constant (ι : R →+* K) (s : PowerSeries R) :
    constantCoeff (jetLongSeries ι s) = ι (constantCoeff s) / 12 := by
  rw [jetLongSeries,map_mul,constantCoeff_C,← coeff_zero_eq_constantCoeff,coeff_map,
    coeff_zero_eq_constantCoeff,div_eq_mul_inv]

theorem jetLong_values (ι : R →+* K) (hι : ∀ a, ‖ι a‖ ≤ 1)
    (u : K) (hu : ‖u‖ < 1) :
    ∃ e : PowerSeries R →+* K, e X = u ∧
      (∀ s : PowerSeries R, HasSum (fun n : ℕ => ι (coeff n s) * u^n) (e s)) ∧
      ∀ s : PowerSeries R, (∑' n, coeff n (jetLongSeries ι s) * u^n) = e s / 12 := by
  obtain ⟨e,he,hs⟩ := Q484.Crystal.series_evaluation ι hι u hu
  refine ⟨e,he,hs,fun s => ?_⟩
  rw [div_eq_mul_inv,← (hs s).tsum_eq,← tsum_mul_right]
  apply tsum_congr
  intro n
  rw [jetLongSeries,coeff_mul_C,coeff_map,mul_right_comm]

theorem jetLong_specialize (e : PowerSeries R →+* K) (a₁ a₃ b₂ x y d : PowerSeries R) :
    (fun i => e (jetLongNumerator a₁ a₃ b₂ x y d i) / 12) =
      ![e x+e b₂/12, 2*e y+e a₁*e x+e a₃, e d+e a₁/2] := by
  funext i
  fin_cases i <;> simp [jetLongNumerator,map_ofNat] <;> ring

end Q484.CrystalFull
