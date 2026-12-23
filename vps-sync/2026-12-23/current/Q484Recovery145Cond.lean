import JActualNative17HPFactor
namespace Q484.Native1421
open PowerSeries

theorem recovery145Cond {L : Type} [NormedField L] [IsUltrametricDist L]
    {ι : Type*} (P Q : ι → PowerSeries L) (A B : ℝ)
    (hp : ∀ i, constantCoeff (P i) = 1) (hq : ∀ i, constantCoeff (Q i) = 1)
    (ha : ∀ i n, ‖coeff n (P i)‖ ≤ A^n) (hb : ∀ i n, ‖coeff n (Q i)‖ ≤ B^n) :
    let C := max 1 (max A B)
    ∃ r : ℝ, 0 < r ∧ r = C⁻¹ ∧ ∀ i n,
      ‖coeff n (P i * Q i)‖ ≤ C^n ∧ ‖coeff n (P i * Q i)⁻¹‖ ≤ C^n ∧
      ‖coeff n (P i * Q i)‖ * r^n ≤ 1 ∧ ‖coeff n (P i * Q i)⁻¹‖ * r^n ≤ 1 := by
  intro C
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C⁻¹,inv_pos.mpr hc,rfl,?_⟩
  intro i n
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (ha i 1)
  have hB : 0 ≤ B := by simpa using (norm_nonneg _).trans (hb i 1)
  have bounds := hpSeries_factor_bound (P i) (Q i) (hp i) (hq i) hc.le
    (fun k => (ha i k).trans (pow_le_pow_left₀ hA
      ((le_max_left A B).trans (le_max_right 1 (max A B))) k))
    (fun k => (hb i k).trans (pow_le_pow_left₀ hB
      ((le_max_right A B).trans (le_max_right 1 (max A B))) k))
  have disk (x : ℝ) (hx : x ≤ C^n) : x * (C⁻¹)^n ≤ 1 := by
    calc
      _ ≤ C^n * (C⁻¹)^n := mul_le_mul_of_nonneg_right hx (by positivity)
      _ = 1 := by rw [← mul_pow,mul_inv_cancel₀ hc.ne',one_pow]
  exact ⟨bounds.1 n,bounds.2 n,disk _ (bounds.1 n),disk _ (bounds.2 n)⟩
#print axioms recovery145Cond
end Q484.Native1421
