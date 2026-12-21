import JTTowerRate
namespace Q484.Mixed

theorem towerSmallOfSplitDensityRate {p c bound N m R a b k : ℕ}
    (hn : 0 < N) (hc : 2 ≤ c) (ht : c ≤ p^2)
    (collision : 2 * (p^2 * p^2) < N)
    (hr : 1 ≤ R) (hrate : 2*m*N ≤ R^k)
    (hp : R^a * p^2 ≤ R^b) (hb : R^b * bound ≤ N)
    (hk : k ≤ a*c) :
    (p^2 * p^2) * N^(p^2-1) +
      (m*N) * ((p^2).choose c * (bound^c * N^(p^2-c))) < N^(p^2) := by
  have hdensity : R^a * (p^2 * bound) ≤ N := by
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right bound hp).trans hb
  exact towerSmallOfDensityRate hn hc ht collision hr hrate hdensity hk
end Q484.Mixed
