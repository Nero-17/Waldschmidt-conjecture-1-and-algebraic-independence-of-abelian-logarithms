import Mathlib

open Filter
namespace Q484.Main

theorem shiftL_subpower (Rs : ℕ → ℝ) (A₀ : ℝ) (ha : 40 < A₀)
    (hone : ∀ᶠ n in atTop, 1 ≤ Rs n)
    (hR : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, Rs n ≤ (n : ℝ) ^ ε) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (⌈Rs n ^ (2 * A₀ + 5)⌉₊ : ℝ) ≤ (n : ℝ) ^ δ := by
  intro δ hδ
  have hk : 0 < 2 * A₀ + 5 := by linarith
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (δ / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < δ / 2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hone, hR (δ / 2 / (2 * A₀ + 5)) (by positivity),
    ht.eventually (eventually_ge_atTop (2 : ℝ)), eventually_ge_atTop (1 : ℕ)] with n hr h h₂ hn
  change 2 ≤ (n : ℝ) ^ (δ / 2) at h₂
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hr' : 0 ≤ Rs n := by linarith
  have hpow := Real.rpow_le_rpow hr' h hk.le
  rw [← Real.rpow_mul hn'.le, div_mul_cancel₀ _ hk.ne'] at hpow
  have hc := Nat.ceil_lt_add_one (Real.rpow_nonneg hr' (2 * A₀ + 5))
  calc
    _ ≤ (n : ℝ) ^ (δ / 2) + 1 := by linarith only [hc, hpow]
    _ ≤ (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (δ / 2) := by nlinarith
    _ = _ := by rw [← Real.rpow_add hn', add_halves]

end Q484.Main
