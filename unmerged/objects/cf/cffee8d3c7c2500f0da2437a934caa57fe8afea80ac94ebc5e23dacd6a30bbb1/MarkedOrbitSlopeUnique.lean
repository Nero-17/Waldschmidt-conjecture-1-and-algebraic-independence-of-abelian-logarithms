import Mathlib
namespace Q484.HeightFull
open Filter Topology
theorem markedOrbitSlopeUnique (p : ℕ) [hp : Fact p.Prime]
    {G : Type*} [AddCommGroup G] (f g : G →+ ℚ_[p]) (F : ℚ_[p] → ℚ_[p])
    (slope : Tendsto (fun z => F z / z) (𝓝[≠] 0) (𝓝 1))
    (k : ℕ) (hk : 0 < k)
    (zero : ∀ x, f (k • x) = 0 → k • x = 0)
    (agree : ∀ x, f (k • x) ≠ 0 → g (k • x) = F (f (k • x))) :
    f = g := by
  have kn : (k : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  ext x
  apply mul_left_cancel₀ kn
  rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← map_nsmul, ← map_nsmul]
  by_cases hx : f (k • x) = 0
  · rw [zero x hx, map_zero, map_zero]
  have pn : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hseq : Tendsto (fun n : ℕ => f (k • (p^n • x))) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p:ℚ_[p]))
        (Padic.norm_p_lt_one (p := p)))
      have ht' : Tendsto (fun n : ℕ => (p:ℚ_[p]) ^ n) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [norm_pow] using ht)
      have hu := ht'.mul_const (f (k • x))
      rw [zero_mul] at hu
      refine hu.congr' ?_
      filter_upwards with n
      rw [smul_comm k (p^n : ℕ), map_nsmul f (p^n), nsmul_eq_mul (p^n), Nat.cast_pow]
    · filter_upwards with n
      change f (k • (p^n • x)) ≠ 0
      rw [smul_comm, map_nsmul, nsmul_eq_mul, Nat.cast_pow]
      exact mul_ne_zero (pow_ne_zero _ pn) hx
  have hlim : Tendsto (fun _ : ℕ => g (k • x) / f (k • x)) atTop (𝓝 1) := by
    refine (slope.comp hseq).congr' ?_
    filter_upwards with n
    have hne : f (k • (p^n • x)) ≠ 0 := by
      rw [smul_comm, map_nsmul, nsmul_eq_mul, Nat.cast_pow]
      exact mul_ne_zero (pow_ne_zero _ pn) hx
    rw [Function.comp_apply, ← agree _ hne, smul_comm k (p^n : ℕ)]
    simp only [map_nsmul, nsmul_eq_mul, Nat.cast_pow]
    exact mul_div_mul_left _ _ (pow_ne_zero n pn)
  exact ((div_eq_one_iff_eq hx).mp (tendsto_nhds_unique tendsto_const_nhds hlim)).symm
#print axioms markedOrbitSlopeUnique
end Q484.HeightFull
