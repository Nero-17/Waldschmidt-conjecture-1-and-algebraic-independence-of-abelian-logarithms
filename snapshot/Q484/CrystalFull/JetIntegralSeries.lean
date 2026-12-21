import Q484.CrystalFull.JetStandardBase
namespace Q484.CrystalFull
open PowerSeries
variable {R K : Type*} [CommRing R] [NormedField K]

theorem jetSeries_integral (ι : R →+* K) (hι : ∀ a, ‖ι a‖ ≤ 1)
    {ρ : ℝ} (hr : 0 < ρ) (hr' : ρ ≤ 1) (f : PowerSeries R) :
    JetSeriesBound ρ 1 (PowerSeries.map ι f) := by
  intro n
  rw [PowerSeries.coeff_map]
  exact mul_le_one₀ (hι _) (by positivity) (pow_le_one₀ hr.le hr')

theorem jetSeries_inverse (ι : R →+* K) (hι : ∀ a, ‖ι a‖ ≤ 1)
    {ρ : ℝ} (hr : 0 < ρ) (hr' : ρ ≤ 1) (f : PowerSeries R)
    (hf : IsUnit (constantCoeff f)) :
    JetSeriesBound ρ 1 (PowerSeries.map ι f)⁻¹ := by
  obtain ⟨g,hg⟩ := isUnit_iff_exists_inv.mp (PowerSeries.isUnit_iff_constantCoeff.mpr hf)
  have eq := congrArg (PowerSeries.map ι) hg
  rw [map_mul,map_one] at eq
  have h : (PowerSeries.map ι f)⁻¹ = PowerSeries.map ι g := by
    apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one eq)
    have h0 : constantCoeff (PowerSeries.map ι f) ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff,PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff]
      exact (hf.map ι).ne_zero
    rw [PowerSeries.mul_inv_cancel _ h0,eq]
  rw [h]
  exact jetSeries_integral ι hι hr hr' g

theorem jetSeries_scale {ρ M : ℝ} (x : PowerSeries K) (a : K)
    (h : JetSeriesBound ρ M x) : JetSeriesBound ρ (M*‖a‖) (x*C a) := by
  intro n
  rw [coeff_mul_C,norm_mul,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (h n) (norm_nonneg _)

theorem jetSeries_pad {ρ M A : ℝ} {x : PowerSeries K} (h : JetSeriesBound ρ M x)
    (le : M ≤ A) : JetSeriesBound ρ A x := fun n => (h n).trans le

end Q484.CrystalFull
