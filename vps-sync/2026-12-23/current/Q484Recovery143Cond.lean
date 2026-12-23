import JActualNative17HPFactor
import Q484.HeightGrid.HValue
namespace Q484.Native1421
open PowerSeries Q484.HeightGrid

theorem hpSeries_common_disk {L : Type} [NormedField L] [CompleteSpace L] [IsUltrametricDist L]
    (P Q : PowerSeries L) (hP : constantCoeff P = 1) (hQ : constantCoeff Q = 1)
    {B : ℝ} (hB : 0 ≤ B) (hp : ∀ n, ‖coeff n P‖ ≤ B^n)
    (hq : ∀ n, ‖coeff n Q‖ ≤ B^n) (q : L) (hd : B * ‖q‖ < 1) :
    Summable (fun n : ℕ => ‖coeff n (P * Q) * q ^ n‖) ∧
    Summable (fun n : ℕ => ‖coeff n (P * Q)⁻¹ * q ^ n‖) ∧
    hValue (P * Q)⁻¹ q * hValue (P * Q) q = 1 ∧
    hValue (P * Q)⁻¹ q = (hValue (P * Q) q)⁻¹ ∧
    hValue (P * Q) q ≠ 0 ∧ hValue (P * Q)⁻¹ q ≠ 0 := by
  obtain ⟨h,h'⟩ := hpSeries_factor_bound P Q hP hQ hB hp hq
  have hs := hValue_summable (P := P * Q) (A := 1) (fun n => by simpa using h n) hB hd
  have ht := hValue_summable (P := (P * Q)⁻¹) (A := 1) (fun n => by simpa using h' n) hB hd
  have hm : hValue (P * Q)⁻¹ q * hValue (P * Q) q = 1 := by
    rw [← hValue_mul ht hs, (hpSeries_factor P Q hP hQ).2.2.1]
    unfold hValue
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [PowerSeries.coeff_one, hn, Ne.symm hn]
  refine ⟨hs, ht, hm, eq_inv_of_mul_eq_one_left hm, ?_, ?_⟩
  · intro hzero
    rw [hzero, mul_zero] at hm
    exact zero_ne_one hm
  · intro hzero
    rw [hzero, zero_mul] at hm
    exact zero_ne_one hm
end Q484.Native1421
