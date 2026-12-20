import Q484.Crystal.ExceptionFourLiouville
import Q484.MixedSlots.RowEstimate

namespace Q484.Crystal
open Q484.MixedSlots Q484.General Q484.Stopping

theorem exceptionFourLiouvilleRows {ι : Type} [Fintype ι] {h : ι → ℂ}
    (A : (ι → ℂ) →L[ℂ] (ι → ℂ)) (ha : ∀ i, IsAlgebraic ℚ (A h i)) :
    ∃ N : ℕ, ∀ {F : Set (ι → ℤ)} {n : ℕ}, N ≤ n →
      (∀ v ∈ equationSpace ℂ F, A v ∈ equationSpace ℂ F) →
      Metric.infDist h (equationSpace ℂ F : Set _) ≤ ((2:ℝ)^(n^5))⁻¹ →
      (∀ f ∈ F, ∀ i, ‖(f i : ℂ)‖ ≤ (2:ℝ)^n) → A h ∈ equationSpace ℂ F := by
  obtain ⟨C,hC,m,lower⟩ := exceptionFourLiouville (A h) ha
  obtain ⟨s,hs⟩ := pow_unbounded_of_one_lt
    ((Fintype.card ι : ℝ) * ‖A‖ * C) (by norm_num : (1:ℝ) < 2)
  refine ⟨s + m + 2, ?_⟩
  intro F n hn stable close rows
  have hb : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  have upper := slotRowEstimate A stable close hb rows
  apply (equationSpace_iff _ _ _).mpr
  intro f hf
  by_contra hne
  have hl := lower f _ hb (rows f hf) hne
  have ht := hl.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (upper f hf) hC.le) (by positivity))
  have he : n + n + n * m ≤ n^5 := by
    calc
      _ = n * (m+2) := by ring
      _ ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_left n (by omega)
      _ ≤ n^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hs' := hs.trans_le (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show s ≤ n by omega))
  apply (not_lt_of_ge ht)
  calc
    _ = ((2:ℝ)^(n^5))⁻¹ * (((Fintype.card ι : ℝ) * ‖A‖ * C) * 2^n * (2^n)^m) := by ring
    _ < ((2:ℝ)^(n^5))⁻¹ * (2^n * 2^n * (2^n)^m) := by
      gcongr
    _ ≤ 1 := by
      rw [← pow_mul, ← pow_add, ← pow_add, inv_mul_le_iff₀ (by positivity), mul_one]
      exact pow_le_pow_right₀ (by norm_num) he

#print axioms exceptionFourLiouvilleRows
end Q484.Crystal
