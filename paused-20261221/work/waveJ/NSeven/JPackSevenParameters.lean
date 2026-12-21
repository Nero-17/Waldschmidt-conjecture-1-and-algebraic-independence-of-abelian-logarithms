import JPackSevenActualShell
namespace Q484.PackSeven

theorem cutoff_box_bits (L m b d : ℕ) (hL : L ≤ m^2) (hm : m ≤ 2^b) :
    (4 * (L : ℝ) + 1)^d ≤ (2 : ℝ)^((2*b+3)*d) := by
  have hsq : L ≤ 2^(2*b) := by
    rw [Nat.mul_comm, pow_mul]
    exact hL.trans (Nat.pow_le_pow_left hm 2)
  have hcount : 4*L+1 ≤ 2^(2*b+3) := by
    have hone : 1 ≤ (2 : ℕ)^(2*b) := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
    rw [pow_add]
    omega
  rw [pow_mul]
  exact_mod_cast Nat.pow_le_pow_left hcount d

theorem cutoff_weight_bits (L m b T J n : ℕ) (D : ℝ)
    (hL : L ≤ m^2) (hm : m ≤ 2^b) (hD0 : 0 ≤ D) (hD : D ≤ (2 : ℝ)^T) :
    (D * ((2 : ℝ)^(n+1) * L))^J ≤ (2 : ℝ)^((T+1+2*b)*J) * ((2 : ℝ)^J)^n := by
  have hsq : L ≤ 2^(2*b) := by
    rw [Nat.mul_comm, pow_mul]
    exact hL.trans (Nat.pow_le_pow_left hm 2)
  have hr : (L : ℝ) ≤ (2 : ℝ)^(2*b) := by exact_mod_cast hsq
  calc
    _ ≤ ((2 : ℝ)^T * ((2 : ℝ)^(n+1) * (2 : ℝ)^(2*b)))^J := by
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul hD
        (mul_le_mul_of_nonneg_left hr (by positivity)) (by positivity) (by positivity)) J
    _ = (2 : ℝ)^((T+(n+1+2*b))*J) := by rw [pow_mul (2 : ℝ) (T+(n+1+2*b)), pow_add (2 : ℝ) T, pow_add (2 : ℝ) (n+1)]
    _ = _ := by
      rw [← pow_mul, ← pow_add]
      congr 1
      ring

theorem paper_cutoff_params {d : ℕ} (c w : (Fin d → ℤ) → ℂ)
    (q H J m b T : ℕ) (C η D : ℝ) (hC : 0 ≤ C) (hη : 0 < η)
    (hD0 : 0 ≤ D) (hD : D ≤ (2 : ℝ)^T)
    (hL : ⌈4*(C*q/η)⌉₊ ≤ m^2) (hm : m ≤ 2^b)
    (hw : ∀ n, ∀ u ∈ integerShell d ⌈4*(C*q/η)⌉₊ n,
      ‖w u‖ ≤ (D * ((2 : ℝ)^(n+1) * (⌈4*(C*q/η)⌉₊ : ℝ)))^J)
    (ha : ∀ u : Fin d → ℤ, ∀ i, u i ≠ 0 →
      ‖c u‖ ≤ (2 : ℝ)^H * min 1 (((C*q/η)/‖frequency (u i)‖)^q))
    (hbudget : (2*b+3)*d+(T+1+2*b)*J+H+1 ≤ q) (hslope : J+d+1 ≤ q) :
    Summable (fun n => ‖∑ u ∈ integerShell d ⌈4*(C*q/η)⌉₊ n, w u * c u‖) ∧
      ‖∑' n, ∑ u ∈ integerShell d ⌈4*(C*q/η)⌉₊ n, w u * c u‖ ≤ (1/2 : ℝ)^q := by
  exact actual_shell_tail c w q H ((T+1+2*b)*J) J ((2*b+3)*d) (C*q/η)
    (by positivity) (cutoff_box_bits _ m b d hL hm)
    (fun n u hu => (hw n u hu).trans (cutoff_weight_bits _ m b T J n D hL hm hD0 hD))
    ha hbudget hslope

end Q484.PackSeven

