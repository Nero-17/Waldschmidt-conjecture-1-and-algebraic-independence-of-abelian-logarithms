import Mathlib

namespace Q484.CrystalFull
open PowerSeries
variable {K : Type*} [NormedField K]

private theorem jet_direction_geometric {ρ : ℝ} (hr : 0 < ρ) (hr1 : ρ < 1) (n : ℕ) :
    (n : ℝ)*ρ^n ≤ ρ/(1-ρ) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact div_nonneg hr.le (sub_nonneg.mpr hr1.le)
  | succ n ih =>
    have h : ρ^(n+1) ≤ ρ := by
      rw [pow_succ]
      exact mul_le_of_le_one_left hr.le (pow_le_one₀ hr.le hr1.le)
    calc
      _ = (n : ℝ)*ρ^n*ρ + ρ^(n+1) := by rw [Nat.cast_succ,pow_succ]; ring
      _ ≤ ρ/(1-ρ)*ρ + ρ := add_le_add (mul_le_mul_of_nonneg_right ih hr.le) h
      _ = _ := by
        have hn : 1-ρ ≠ 0 := (sub_pos.mpr hr1).ne'
        field_simp
        <;> ring

theorem jetDirectionBoundSharp (f : PowerSeries K) {ρ q M : ℝ}
    (hr : 0 < ρ) (hr1 : ρ < 1) (hc : ‖coeff 0 f‖ ≤ M)
    (h : ∀ n : ℕ, 0 < n → ‖coeff n f‖ ≤ q*n) (n : ℕ) :
    ‖coeff n f‖*ρ^n ≤ max M (q*ρ/(1-ρ)) := by
  have hq : 0 ≤ q := by simpa using (norm_nonneg _).trans (h 1 Nat.one_pos)
  by_cases hn : n = 0
  · rw [hn,pow_zero,mul_one]
    exact hc.trans (le_max_left _ _)
  apply le_max_of_le_right
  refine (mul_le_mul_of_nonneg_right (h n (Nat.pos_of_ne_zero hn)) (pow_nonneg hr.le n)).trans ?_
  rw [mul_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (jet_direction_geometric hr hr1 n) hq

theorem jetDirectionBound (f : PowerSeries K) {ρ q M : ℝ}
    (hr : 0 < ρ) (hr1 : ρ < 1) (hc : ‖coeff 0 f‖ ≤ M)
    (h : ∀ n : ℕ, 0 < n → ‖coeff n f‖ ≤ q*n) (n : ℕ) :
    ‖coeff n f‖*ρ^n ≤ max M (q*ρ/(1-ρ)^2) := by
  have hq : 0 ≤ q := by simpa using (norm_nonneg _).trans (h 1 Nat.one_pos)
  apply (jetDirectionBoundSharp f hr hr1 hc h n).trans
  apply max_le_max le_rfl
  have hd := sub_pos.mpr hr1
  apply div_le_div_of_nonneg_left (mul_nonneg hq hr.le) (pow_pos hd 2)
  rw [sq]
  exact mul_le_of_le_one_right hd.le (sub_le_self _ hr.le)

end Q484.CrystalFull
