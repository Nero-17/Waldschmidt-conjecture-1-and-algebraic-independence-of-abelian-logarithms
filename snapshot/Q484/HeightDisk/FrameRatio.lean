import Q484.HeightDisk.Frame

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option maxHeartbeats 1700000

theorem unitRatio {p : ℝ} (hp : 2 ≤ p) {U V : PowerSeries K}
    (hu : UnitBound (p^3) U) (hv : UnitBound (p^3) V)
    {z : K} (hz : ‖z‖ ≤ (p^6)⁻¹) :
    hValue (U * V⁻¹) z = hValue U z / hValue V z := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hr : p^3 * ‖z‖ < 1 := by
    calc
      _ ≤ p^3 * (p^6)⁻¹ := mul_le_mul_of_nonneg_left hz (by positivity)
      _ < 1 := by
        rw [← div_eq_mul_inv,div_lt_one (by positivity)]
        exact pow_lt_pow_right₀ hp1 (by decide)
  have hi := hv.inv (one_le_pow₀ hp1.le)
  have hs (S : PowerSeries K) (h : UnitBound (p^3) S) :=
    hValue_summable (P := S) (A := 1) (B := p^3)
      (fun n => by simpa using h.2 n) (by positivity) hr
  rw [hValue_mul (hs U hu) (hs V⁻¹ hi),
    (hValue_unit hv.1 (fun n => ⟨hv.2 n,hi.2 n⟩) (by positivity) hr).2, div_eq_mul_inv]

theorem rationalFrame_eq {p : ℝ} (hp : 2 ≤ p) {U V : PowerSeries K}
    (hu : UnitBound (p^3) U) (hv : UnitBound (p^3) V)
    (z t q : K) (hz : ‖z‖ ≤ (p^6)⁻¹) (hq : ‖q‖ ≤ (p^6)⁻¹) :
    rationalFrame (U * V⁻¹) z t q =
      hValue U q * hValue U z / hValue U (z+q) *
      (hValue V (z+q) / (hValue V z * hValue V q)) * frameExp t q := by
  have hzq := (IsUltrametricDist.norm_add_le_max z q).trans (max_le hz hq)
  rw [rationalFrame,unitRatio hp hu hv hq,unitRatio hp hu hv hz,unitRatio hp hu hv hzq]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

#print axioms rationalFrame_eq
end Q484.HeightDisk
