import Q484.HeightDisk.LongDisk
import Q484.HeightGrid.HValueUnit

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

theorem DiskUnit.norm_hValue {p : ℝ} {S : PowerSeries K} (hs : DiskUnit p S)
    {q : K} (hq : ‖q‖ ≤ (p^6)⁻¹) : ‖hValue S q‖ = 1 := by
  obtain ⟨u,hu,hn⟩ := hs q hq
  unfold hValue
  rw [hu.tsum_eq,hn]

theorem UnitBound.hValue_inv {p : ℝ} {S : PowerSeries K} (hs : UnitBound (p^5) S)
    (hp : 2 ≤ p) {q : K} (hq : ‖q‖ ≤ (p^6)⁻¹) :
    hValue S q * hValue S⁻¹ q = 1 := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hr : p^5 * ‖q‖ < 1 := by
    calc
      _ ≤ p^5 * (p^6)⁻¹ := mul_le_mul_of_nonneg_left hq (by positivity)
      _ = p⁻¹ := by field_simp
      _ < 1 := inv_lt_one_of_one_lt₀ hp1
  obtain ⟨hne,hi⟩ := hValue_unit hs.1
    (fun n => ⟨hs.2 n,(hs.inv (one_le_pow₀ hp1.le)).2 n⟩) (by positivity) hr
  rw [hi,mul_inv_cancel₀ hne]

#print axioms DiskUnit.norm_hValue
#print axioms UnitBound.hValue_inv
end Q484.HeightDisk
