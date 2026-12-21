import JLShiftDecay
namespace Q484.Main
open Q484.OneEquation
theorem shift_exponent_common (A B ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℕ, A + 1 < 1 * (c : ℝ) ∧ B + 1 < (ε / 2) * (c : ℝ) := by
  have hp : 0 < ε / 2 := half_pos hε
  obtain ⟨c, hc⟩ := exists_nat_gt (max (A + 1) ((B + 1) / (ε / 2)))
  obtain ⟨hf, hi⟩ := max_lt_iff.mp hc
  exact ⟨c, by simpa only [one_mul] using hf, ((div_lt_iff₀ hp).mp hi).trans_eq (mul_comm _ _)⟩

theorem shift_bound_risk (T L M G N : ℕ) (A C δ : ℝ) (c : ℕ)
    (hn : (3:ℝ) ≤ N) (ht : (T:ℝ) ≤ (N:ℝ)^A)
    (hm : (M:ℝ) / G ≤ C * (N:ℝ)^(-(δ+δ)))
    (hl : (L:ℝ)*C ≤ (N:ℝ)^δ) (hc : A + 1 < δ * (c:ℝ)) :
    (T:ℝ) * (L:ℝ)^c * ((M:ℝ)/G)^c < 1/3 := by
  have hp : 0 < (N:ℝ) := by linarith
  have single : (L:ℝ) * ((M:ℝ)/G) ≤ (N:ℝ)^(-δ) := by
    refine (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg L)).trans ?_
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right hl (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hp]
    congr 1
    ring
  have h := jLShiftRiskUniform hn ht (by positivity) single c hc
  rw [mul_pow, ← mul_assoc] at h
  exact h

theorem shift_finite_ratio (N M G C : ℕ) (hn : (3:ℝ) ≤ N) (hg : 0 < G)
    (h : M * N ^ 2 ≤ C * G) :
    (M : ℝ) / G ≤ (C : ℝ) * (N : ℝ) ^ (-(1+1:ℝ)) := by
  have hp : (0:ℝ) < N := by linarith
  have hg' : (0:ℝ) < G := by exact_mod_cast hg
  rw [Real.rpow_neg hp.le, Real.rpow_add hp, Real.rpow_one, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ hg' (by positivity)).mpr
  rw [← pow_two]
  exact_mod_cast h
end Q484.Main
#print axioms Q484.Main.shift_bound_risk
#print axioms Q484.Main.shift_finite_ratio
