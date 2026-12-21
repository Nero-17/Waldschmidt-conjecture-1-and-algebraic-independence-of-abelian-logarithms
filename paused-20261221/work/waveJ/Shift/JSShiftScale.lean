import Mathlib
open Filter
namespace Q484.Main
theorem shift_ceil_le_twice (R A : ℝ) (hR : 1 ≤ R) (hA : 0 ≤ A) :
    (⌈R ^ (2 * A + 5)⌉₊ : ℝ) ≤ 2 * R ^ (2 * A + 5) := by
  have h : 1 ≤ R ^ (2 * A + 5) := Real.one_le_rpow hR (by linarith)
  have hc := Nat.ceil_lt_add_one (show 0 ≤ R ^ (2 * A + 5) by linarith)
  linarith

theorem shift_absorb (L : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, L n ≤ (n : ℝ)^ε)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, L n * C ≤ (n : ℝ)^δ := by
  have hp := half_pos hδ
  have ht : Tendsto (fun n : ℕ => (n : ℝ)^(δ/2)) atTop atTop :=
    (tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop
  filter_upwards [hsmall _ hp, ht.eventually (eventually_ge_atTop C),
    eventually_gt_atTop (0 : ℕ)] with n hl hc hn
  calc
    _ ≤ (n : ℝ)^(δ/2) * (n : ℝ)^(δ/2) := mul_le_mul hl hc hC (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity : (0 : ℝ) < n), add_halves]

theorem shift_block_remaining (R A p : ℝ) (hR : 1 ≤ R)
    (hp : R ^ (-A - 2) ≤ p) :
    R ^ (A + 3) ≤ (⌈R ^ (2 * A + 5)⌉₊ : ℝ) * p := by
  have hr : 0 < R := by linarith
  calc
    R ^ (A + 3) = R ^ (2 * A + 5) * R ^ (-A - 2) := by
      rw [← Real.rpow_add hr]
      congr 1
      ring
    _ ≤ _ := mul_le_mul (Nat.le_ceil _) hp (by positivity) (by positivity)
end Q484.Main
#print axioms Q484.Main.shift_block_remaining
#print axioms Q484.Main.shift_absorb
