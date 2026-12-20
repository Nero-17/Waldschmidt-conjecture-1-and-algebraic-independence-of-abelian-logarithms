import Mathlib
namespace Q484.Mixed

variable {p t c s n deleted bad a : ℕ} {R b C C₀ : ℝ}

private theorem floorRank (hR : 0 ≤ R) (h : (p:ℝ) * R^31 ≤ (n:ℝ) * b)
    (hb : b ≤ (a:ℝ)) : p * ⌊R⌋₊^31 ≤ a * n := by
  have h' : (p:ℝ) * ((⌊R⌋₊:ℝ)^31) ≤ (a:ℝ) * n := by
    rw [mul_comm (a:ℝ)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.floor_le hR) 31) (Nat.cast_nonneg p)).trans
      (h.trans (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n)))
  exact_mod_cast h'

theorem commonRankFloor (hR : 0 ≤ R)
    (hp : (p:ℝ) * R^31 ≤ (n:ℝ) * (2 * (c:ℝ))) :
    p * ⌊R⌋₊^31 ≤ 2*c*n :=
  floorRank hR hp (by push_cast; exact le_rfl)

theorem commonRankLeft (hR : 0 < R) (hp : (p:ℝ) * R^31 ≤ (n:ℝ) * b)
    (hC : b ≤ C*R) : (p:ℝ) ≤ C*(R^30)⁻¹*n := by
  apply (mul_le_mul_iff_left₀ (pow_pos hR 31)).mp
  refine hp.trans ((mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg n)).trans_eq ?_)
  rw [show (31:ℕ) = 30 + 1 by decide, pow_succ]
  field_simp

theorem commonRankBudget (hR : 0 < R)
    (hdel : (deleted:ℝ) * R^31 ≤ (n:ℝ) * b)
    (hp : (p:ℝ) * R^31 ≤ (n:ℝ) * (2 * (c:ℝ)))
    (ht : (t:ℝ) * R^31 ≤ (n:ℝ) * (2 * (s:ℝ)))
    (ha : b + 2*(c:ℝ) + 4*(s:ℝ) ≤ (a:ℝ)) (hC : b + 2*(c:ℝ) ≤ C*R) :
    (deleted + p + 2*t) * ⌊R⌋₊^31 ≤ a*n ∧
    ((deleted + p : ℕ) : ℝ) ≤ C*(R^30)⁻¹*n ∧ p * ⌊R⌋₊^31 ≤ a*n := by
  have hdp : ((deleted+p:ℕ):ℝ) * R^31 ≤ (n:ℝ)*(b + 2*(c:ℝ)) := by
    rw [Nat.cast_add, add_mul, mul_add]
    exact add_le_add hdel hp
  have hall : ((deleted + p + 2*t : ℕ):ℝ) * R^31 ≤ (n:ℝ)*(b + 2*(c:ℝ) + 4*(s:ℝ)) := by
    rw [Nat.cast_add, add_mul, mul_add, Nat.cast_mul, Nat.cast_ofNat]
    refine add_le_add hdp ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  have hb := floorRank hR.le hall ha
  exact ⟨hb, commonRankLeft hR hdp hC,
    (Nat.mul_le_mul_right _ (show p ≤ deleted + p + 2*t by omega)).trans hb⟩

theorem commonCorrBudget (hR : 0 < R)
    (hbad : (bad:ℝ) ≤ C₀*(R^30)⁻¹*n)
    (hp : (p:ℝ) * R^31 ≤ (n:ℝ) * (2 * (c:ℝ)))
    (ha : 2*c ≤ a) (hC : 2*(c:ℝ) ≤ (C-C₀)*R) :
    ((bad+p:ℕ):ℝ) ≤ C*(R^30)⁻¹*n ∧ p * ⌊R⌋₊^31 ≤ a*n := by
  refine ⟨?_,(commonRankFloor hR.le hp).trans (Nat.mul_le_mul_right _ ha)⟩
  rw [Nat.cast_add]
  exact (add_le_add hbad (commonRankLeft hR hp hC)).trans_eq (by ring)

#print axioms commonRankBudget
#print axioms commonCorrBudget
end Q484.Mixed
