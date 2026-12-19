import Q484.HeightDisk.UnitOps
import Q484.HeightGrid.HValue

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {p : ℝ} {T : PowerSeries K} {q r : K}

private theorem flowPow {R : ℝ} (hq : ‖q‖ ≤ R) (hr : ‖r‖ ≤ R) (n : ℕ) :
    ‖q^(n+1) - r^(n+1)‖ ≤ R^n * ‖q-r‖ := by
  have hR := (norm_nonneg q).trans hq
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show q^(n+1+1) - r^(n+1+1) =
      q*(q^(n+1)-r^(n+1)) + r^(n+1)*(q-r) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, pow_succ' R, mul_assoc]
      exact mul_le_mul hq ih (norm_nonneg _) hR
    · rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hr _) (norm_nonneg _)

theorem flowRemainder (hp : 1 < p) (ht : UnitBound p T)
    (hq : ‖q‖ ≤ (p^6)⁻¹) (hr : ‖r‖ ≤ (p^6)⁻¹) :
    ‖(q*hValue T q - q) - (r*hValue T r - r)‖ ≤ (p^5)⁻¹ * ‖q-r‖ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hlt : (p^5)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp (by decide))
  have he : p * (p^6)⁻¹ = (p^5)⁻¹ := by field_simp
  have hs (x : K) (hx : ‖x‖ ≤ (p^6)⁻¹) :
      HasSum (fun n : ℕ => coeff (n+1) T * x^(n+1+1)) (x*hValue T x - x) := by
    have h := hValue_summable (P := T) (A := 1) (B := p) (q := x)
      (fun n => by simpa using ht.2 n) hp0.le
      ((mul_le_mul_of_nonneg_left hx hp0.le).trans_lt (he.trans_lt hlt))
    have h0 : coeff 0 T = 1 := by simpa only [coeff_zero_eq_constantCoeff] using ht.1
    have htail := (hasSum_nat_add_iff' 1).mpr h.of_norm.hasSum
    simp only [Finset.range_one, Finset.sum_singleton, h0, pow_zero, mul_one] at htail
    convert htail.mul_left x using 1
    · funext n
      ring
    · unfold hValue
      ring
  rw [← ((hs q hq).sub (hs r hr)).tsum_eq]
  apply IsUltrametricDist.norm_tsum_le_of_forall_le
  intro n
  rw [← mul_sub, norm_mul]
  refine (mul_le_mul (ht.2 (n+1)) (flowPow hq hr (n+1)) (norm_nonneg _) (by positivity)).trans ?_
  rw [← mul_assoc, ← mul_pow, he, pow_succ]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) hlt.le)) (norm_nonneg _)

theorem flowIsometry (hp : 1 < p) (ht : UnitBound p T)
    (hq : ‖q‖ ≤ (p^6)⁻¹) (hr : ‖r‖ ≤ (p^6)⁻¹) :
    ‖q*hValue T q - r*hValue T r‖ = ‖q-r‖ := by
  by_cases h : q = r
  · simp [h]
  have hlt := (flowRemainder hp ht hq hr).trans_lt
    (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr h))
      (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp (by decide))))
  rw [show q*hValue T q - r*hValue T r = (q-r) +
    ((q*hValue T q - q) - (r*hValue T r - r)) by ring,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le]

#print axioms flowRemainder
#print axioms flowIsometry
end Q484.HeightDisk
