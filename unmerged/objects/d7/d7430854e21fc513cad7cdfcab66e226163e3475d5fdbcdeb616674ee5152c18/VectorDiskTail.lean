import Q484.HeightDisk.ZetaLaw
import Q484.HeightDisk.LongGroupEquiv
namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
open scoped Classical
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option maxHeartbeats 1600000

theorem vectorDiskTail (p : ℝ) (hp : 1 < p) (q : K) (hq : ‖q‖ ≤ (p^10)⁻¹)
    (F : PowerSeries K) (h : UnitBound (p^2) F) :
    ‖hValue F q - (1 + coeff 1 F * q)‖ ≤ (p^6)⁻¹ * ‖q‖ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hr : p^2 * ‖q‖ < 1 := by
    calc
      _ ≤ p^2 * (p^10)⁻¹ := mul_le_mul_of_nonneg_left hq (by positivity)
      _ = (p^8)⁻¹ := by field_simp
      _ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp (by decide))
  have hs := hValue_summable (P := F) (A := 1) (B := p^2) (q := q)
    (fun n => by simpa using h.2 n) (by positivity) hr
  have htail := (hasSum_nat_add_iff' 2).mpr hs.of_norm.hasSum
  have hc : coeff 0 F = 1 := by rw [coeff_zero_eq_constantCoeff,h.1]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,hc,pow_zero,mul_one,pow_one] at htail
  unfold hValue
  rw [← htail.tsum_eq]
  apply IsUltrametricDist.norm_tsum_le_of_forall_le
  intro n
  rw [norm_mul,norm_pow]
  refine (mul_le_mul_of_nonneg_right (h.2 (n+2)) (by positivity : 0 ≤ ‖q‖^(n+2))).trans ?_
  rw [← mul_pow,pow_add]
  refine (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) hr.le)).trans ?_
  calc
    _ = (p^4 * ‖q‖) * ‖q‖ := by ring
    _ ≤ (p^4 * (p^10)⁻¹) * ‖q‖ := by gcongr
    _ = _ := by field_simp

theorem vectorDiskZetaBound (F : PowerSeries K) (p : ℝ) (hp : 1 < p)
    (hs : ∀ n, ‖coeff n (sigmaLog F)‖ ≤ (p^2)^n) :
    UnitBound (p^2) (zetaSeries F) := by
  refine ⟨by simp [zetaSeries],?_⟩
  intro n
  cases n with
  | zero => simp [zetaSeries,coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [zetaSeries,map_add,coeff_succ_X_mul,coeff_derivative]
    simp only [coeff_one, Nat.succ_ne_zero,if_false,zero_add,norm_mul]
    have hn : ‖(n:K)+1‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K (n+1)
    exact (mul_le_of_le_one_right (norm_nonneg _) hn).trans (hs _)
#print axioms vectorDiskTail
end Q484.HeightDisk
