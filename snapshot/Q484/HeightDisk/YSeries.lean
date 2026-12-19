import Mathlib

namespace Q484.HeightDisk
open PowerSeries
noncomputable section
variable {K : Type*} [NormedField K]

/-- For F = q²X this is −q³Y/2, since Y = dX/dq. -/
def ySeries (F : PowerSeries K) : PowerSeries K :=
  F - X * derivative F * C (2 : K)⁻¹

theorem ySeries_zero (F : PowerSeries K) (h0 : coeff 0 F = 1) :
    coeff 0 (ySeries F) = 1 := by
  simpa [ySeries, coeff_zero_eq_constantCoeff] using
    (show constantCoeff F = 1 by rwa [← coeff_zero_eq_constantCoeff])

theorem ySeries_succ (F : PowerSeries K) (n : ℕ) :
    coeff (n+1) (ySeries F) =
      coeff (n+1) F - coeff (n+1) F * ((n+1 : ℕ) : K) * (2 : K)⁻¹ := by
  rw [ySeries, map_sub, coeff_mul_C, coeff_succ_X_mul, coeff_derivative, Nat.cast_add_one]

theorem ySeries_one (F : PowerSeries K) (h1 : coeff 1 F = 0) :
    coeff 1 (ySeries F) = 0 := by
  simpa [h1] using ySeries_succ F 0

variable (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]

include p in
private theorem disk_unit (n : ℕ) (hn : ¬ p ∣ n) : ‖(n : K)‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] K) n, norm_algebraMap']
  exact Padic.norm_natCast_eq_one_iff.mpr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hn)

private theorem disk_prime : ‖(p : K)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] K) p, norm_algebraMap', Padic.norm_p]

theorem disk_inv_two : ‖(2 : K)⁻¹‖ ≤ (p : ℝ) := by
  rw [norm_inv]
  by_cases he : p = 2
  · subst p
    have h := disk_prime (K := K) 2
    norm_num at h
    rw [h]
    norm_num
  have h := disk_unit (K := K) p 2 (fun hd =>
    he ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp hd))
  norm_num at h
  rw [h, inv_one]
  exact_mod_cast (Fact.out : p.Prime).one_lt.le

theorem norm_b₂_div_twelve (b₂ : K) (hb : ‖b₂‖ ≤ 1) :
    ‖b₂ / 12‖ ≤ (p : ℝ)^2 := by
  rw [div_eq_mul_inv, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hb).trans ?_
  rw [show (12 : K) = 2^2 * 3 by norm_num, mul_inv_rev, norm_mul, ← inv_pow, norm_pow]
  by_cases he : p = 3
  · subst p
    have h := disk_prime (K := K) 3
    have h' := disk_unit (K := K) 3 2 (by decide)
    norm_num at h h'
    rw [norm_inv, norm_inv, h, h']
    norm_num
  have h := disk_unit (K := K) p 3 (fun hd =>
    he ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_three).mp hd))
  norm_num at h
  rw [norm_inv, h, inv_one, one_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (disk_inv_two (K := K) p) _

variable [IsUltrametricDist K]

theorem ySeries_bound (F : PowerSeries K) (h : ∀ n, ‖coeff n F‖ ≤ (p : ℝ)^n)
    (n : ℕ) : ‖coeff n (ySeries F)‖ ≤ ((p : ℝ)^2)^n := by
  have hp : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  cases n with
  | zero => simpa [ySeries, coeff_zero_eq_constantCoeff] using h 0
  | succ n =>
    rw [ySeries_succ, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [← pow_mul]
      exact (h _).trans (pow_le_pow_right₀ hp (by omega))
    · rw [norm_neg, norm_mul, norm_mul, ← pow_mul]
      have hn : ‖((n+1 : ℕ) : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ _
      exact (mul_le_mul ((mul_le_of_le_one_right (norm_nonneg _) hn).trans (h _))
        (disk_inv_two (K := K) p) (norm_nonneg _) (by positivity)).trans
          (by rw [← pow_succ]; exact pow_le_pow_right₀ hp (by omega))

#print axioms ySeries_zero
#print axioms ySeries_one
#print axioms ySeries_bound
#print axioms norm_b₂_div_twelve
end
end Q484.HeightDisk
