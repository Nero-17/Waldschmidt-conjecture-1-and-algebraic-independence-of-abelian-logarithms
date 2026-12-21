import Mathlib
namespace Q484.Main
variable {R L : Type} [CommRing R] [NormedField L]
theorem norm_ideal_pow_bound (f : R →+* L) (unitBound : ∀ x, ‖f x‖ ≤ 1)
    (ultra : ∀ x y : L, ‖x+y‖ ≤ max ‖x‖ ‖y‖) (I : Ideal R) (r : ℝ)
    (hr : 0 ≤ r) (hi : ∀ x ∈ I, ‖f x‖ ≤ r) (n : ℕ) :
    ∀ x ∈ I ^ n, ‖f x‖ ≤ r ^ n := by
  induction n with
  | zero => intro x _; simpa using unitBound x
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx ⊢
    let J : Ideal R :=
      { carrier := {y | ‖f y‖ ≤ r ^ n * r}
        zero_mem' := by
          change ‖f 0‖ ≤ r ^ n * r
          rw [map_zero, norm_zero]
          exact mul_nonneg (pow_nonneg hr _) hr
        add_mem' := by
          intro a b ha hb
          change ‖f (a + b)‖ ≤ r ^ n * r
          rw [map_add]
          exact (ultra _ _).trans (max_le ha hb)
        smul_mem' := by
          intro a b hb
          change ‖f (a * b)‖ ≤ r ^ n * r
          rw [map_mul, norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (unitBound a)).trans hb }
    have hle : I ^ n * I ≤ J := by
      apply Ideal.mul_le.mpr
      intro a ha b hb
      change ‖f (a * b)‖ ≤ r ^ n * r
      rw [map_mul, norm_mul]
      exact mul_le_mul (ih a ha) (hi b hb) (norm_nonneg _) (pow_nonneg hr _)
    exact hle hx

theorem norm_node_precision (f : R →+* L) (unitBound : ∀ x, ‖f x‖ ≤ 1)
    (ultra : ∀ x y : L, ‖x+y‖ ≤ max ‖x‖ ‖y‖) (I : Ideal R) (r : ℝ)
    (hr : 0 ≤ r) (hi : ∀ x ∈ I, ‖f x‖ ≤ r) (q t : ℕ)
    (x : R) (hx : x ∈ I ^ t) (a : L) (ha : r * ‖a‖ ≤ 1) :
    ‖(2 : L) ^ q * f x * a ^ t‖ ≤ ‖(2 : L)‖ ^ q := by
  rw [norm_mul, norm_mul, norm_pow, norm_pow, mul_assoc]
  refine mul_le_of_le_one_right (by positivity) ?_
  calc
    _ ≤ r ^ t * ‖a‖ ^ t := mul_le_mul_of_nonneg_right
      (norm_ideal_pow_bound f unitBound ultra I r hr hi t x hx) (by positivity)
    _ = (r * ‖a‖) ^ t := (mul_pow _ _ _).symm
    _ ≤ 1 := pow_le_one₀ (mul_nonneg hr (norm_nonneg _)) ha
end Q484.Main
