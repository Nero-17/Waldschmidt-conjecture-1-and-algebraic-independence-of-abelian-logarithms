import Mathlib

namespace Q484.Signed.Direct
open PowerSeries

private theorem two_geom_le (n : ℕ) : (∑ j ∈ Finset.range n, (2:ℝ)^j) ≤ 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,pow_succ]
    linarith

theorem psiUnitInverse_mass {F : Type*} [Field F] (φ : F →+* ℂ)
    {u : PowerSeries F} {B : ℝ} (hB : 1 ≤ B) (hu : constantCoeff u = 1)
    (hb : ∀ h, ‖φ (coeff h u)‖ ≤ B^h) (n : ℕ) :
    ‖φ (coeff n u⁻¹)‖ ≤ (2*B)^n := by
  have hb0 : 0 ≤ B := zero_le_one.trans hB
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [coeff_inv,hu,inv_one]
    by_cases hn : n = 0
    · subst n; simp
    rw [if_neg hn,neg_one_mul,map_neg,norm_neg,map_sum]
    let f : ℕ → ℝ := fun j => if j < n then 2^j * B^n else 0
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (g:=fun ij : ℕ × ℕ => f ij.2) ?_).trans ?_)
    · rintro ⟨i,j⟩ hij
      have hs : i+j=n := by simpa using hij
      simp only [f]
      split_ifs with hj
      · rw [map_mul,norm_mul]
        refine (mul_le_mul (hb i) (ih j hj) (norm_nonneg _) (by positivity)).trans ?_
        rw [mul_pow,← hs,pow_add]
        exact le_of_eq (by ring)
      · simp
    · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun _ j => f j)]
      have href := Finset.sum_range_reflect f (n+1)
      simp only [Nat.add_sub_cancel] at href
      rw [href]
      rw [Finset.sum_range_succ,show f n = 0 by simp [f],add_zero,mul_pow]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (two_geom_le n) (pow_nonneg hb0 n))
      rw [Finset.sum_mul]
      exact le_of_eq (Finset.sum_congr rfl fun j hj => if_pos (Finset.mem_range.mp hj))

#print axioms psiUnitInverse_mass
end Q484.Signed.Direct
