import JSTowerSmall
namespace Q484.Mixed
theorem towerBadOfDensityRate {p c bound N m R a k : ℕ} (hn : 0 < N) (hc : 2 ≤ c) (hr : 1 ≤ R) (hrate : 2*m*N ≤ R^k) (hdensity : R^a * (p^2 * bound) ≤ N) (hk : k ≤ a*c) : 2*m*(p^2 * bound)^c ≤ N^(c-1) := by
  apply Nat.le_of_mul_le_mul_right _ hn
  calc
    2*m*(p^2 * bound)^c * N = (2*m*N)*(p^2 * bound)^c := by ring
    _ ≤ R^(a*c)*(p^2 * bound)^c := Nat.mul_le_mul_right _ (hrate.trans (Nat.pow_le_pow_right hr hk))
    _ = (R^a * (p^2 * bound))^c := by rw [pow_mul R a c, mul_pow (R^a) (p^2 * bound) c]
    _ ≤ N^c := Nat.pow_le_pow_left hdensity _
    _ = N^(c-1)*N := by rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ c by omega)]

theorem towerSmallOfDensityRate {p c bound N m R a k : ℕ} (hn : 0 < N) (hc : 2 ≤ c)
    (ht : c ≤ p^2) (collision : 2 * (p^2 * p^2) < N)
    (hr : 1 ≤ R) (hrate : 2*m*N ≤ R^k) (hdensity : R^a * (p^2 * bound) ≤ N) (hk : k ≤ a*c) :
    (p^2 * p^2) * N^(p^2-1) + (m*N) * ((p^2).choose c * (bound^c * N^(p^2-c))) < N^(p^2) :=
  towerSampleSmallOfBounds hn hc ht collision (towerBadOfDensityRate hn hc hr hrate hdensity hk)
end Q484.Mixed
