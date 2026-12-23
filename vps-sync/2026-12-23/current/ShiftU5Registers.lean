import Mathlib
namespace Q484.Sampling

theorem shiftU5Proper (a k : ℕ) :
    (1+a)^(k+1) - a^(k+1) ≤ (k+1)*(1+a)^k := by
  suffices (1+a)^(k+1) ≤ a^(k+1) + (k+1)*(1+a)^k by omega
  induction k with
  | zero => simp [add_comm]
  | succ k ih =>
    calc
      (1+a)^(k+1+1) = (1+a)^(k+1) + (1+a)^(k+1)*a := by ring
      _ ≤ (1+a)^(k+1) + (a^(k+1)+(k+1)*(1+a)^k)*(1*a) := by
        rw [one_mul]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ih) _
      _ ≤ (1+a)^(k+1) + (a^(k+1)*a+(k+1)*(1+a)^k*(1+a)) := by
        rw [one_mul,add_mul]
        exact Nat.add_le_add_left (Nat.add_le_add_left
          (Nat.mul_le_mul_left _ (by omega : a ≤ 1+a)) _) _
      _ = _ := by ring

theorem shiftU5Registers (H₀ m S N b L k : ℕ) (hm : m*S = N^b) :
    H₀ * (m*S)^(L^k) = H₀ * N^(b*L^k) := by
  rw [hm,pow_mul]

theorem shiftU5Log (N J J' d p k L D : ℕ) (hn : 0 < N)
    (hN : N ≤ D) (hj : J-1+d ≤ D) (hj' : J'-1+p ≤ D) :
    Real.log ((((N^d * (J-1+d).choose d)^(k*L) *
      N^p * (J'-1+p).choose p : ℕ) : ℝ)) ≤
      ((2*(d*(k*L)+p) : ℕ) : ℝ) * Real.log D := by
  have bound (a r : ℕ) (ha : a ≤ D) :
      N^r * a.choose r ≤ D^(2*r) := by
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hN _)
      ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left ha _))
  have h := Nat.mul_le_mul (Nat.pow_le_pow_left (bound _ d hj) (k*L)) (bound _ p hj')
  rw [← pow_mul,← pow_add,show 2*d*(k*L)+2*p = 2*(d*(k*L)+p) by ring,
    ← mul_assoc ((N^d * (J-1+d).choose d)^(k*L)) (N^p) ((J'-1+p).choose p)] at h
  have hpos : 0 < (N^d * (J-1+d).choose d)^(k*L) * N^p * (J'-1+p).choose p :=
    Nat.mul_pos (Nat.mul_pos (pow_pos (Nat.mul_pos (pow_pos hn _)
      (Nat.choose_pos (by omega))) _) (pow_pos hn _)) (Nat.choose_pos (by omega))
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hpos : (0 : ℝ) < _)
    (Nat.cast_le.mpr h)
  rw [Nat.cast_pow,Real.log_pow] at hlog
  exact hlog
end Q484.Sampling
