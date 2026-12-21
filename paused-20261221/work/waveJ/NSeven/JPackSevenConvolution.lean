import Mathlib
open MeasureTheory
namespace Q484.PackSeven

theorem convolution_bound {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (f g : ℕ → X → ℝ) (shift : X → X → X)
    (B : ℝ) (q : ℕ) (h0 : ∀ x, |f 0 x| ≤ 1)
    (hstep : ∀ k < q, ∀ x,
      f (k + 1) x = ∫ y, g k y * f k (shift x y) ∂ν)
    (hg : ∀ k < q, Integrable (fun y => |g k y|) ν)
    (hint : ∀ k < q, ∀ x,
      Integrable (fun y => |g k y| * |f k (shift x y)|) ν)
    (hB : ∀ k < q, (∫ y, |g k y| ∂ν) ≤ B) :
    ∀ k ≤ q, ∀ x, |f k x| ≤ B ^ k := by
  intro k
  induction k with
  | zero => intro _ x; simpa using h0 x
  | succ k ih =>
    intro hk x
    have hkq : k < q := hk
    have hBn : 0 ≤ B :=
      (integral_nonneg (fun y => abs_nonneg (g k y))).trans (hB k hkq)
    rw [hstep k hkq x]
    calc
      _ ≤ ∫ y, |g k y| * |f k (shift x y)| ∂ν := by
        simpa only [Real.norm_eq_abs, abs_mul] using
          (norm_integral_le_integral_norm (μ := ν) (fun y => g k y * f k (shift x y)))
      _ ≤ ∫ y, |g k y| * B ^ k ∂ν := by
        apply integral_mono (hint k hkq x) ((hg k hkq).mul_const _)
        intro y
        exact mul_le_mul_of_nonneg_left (ih hkq.le (shift x y)) (abs_nonneg _)
      _ = (∫ y, |g k y| ∂ν) * B ^ k := by rw [integral_mul_const]
      _ ≤ B * B ^ k := mul_le_mul_of_nonneg_right (hB k hkq) (pow_nonneg hBn _)
      _ = B ^ (k + 1) := (pow_succ' B k).symm

theorem leibniz_bound (q : ℕ) (f g : ℕ → ℂ) (A B : ℝ)
    (hf : ∀ k ≤ q, ‖f k‖ ≤ A * B ^ k) (hg : ∀ k ≤ q, ‖g k‖ ≤ B ^ k) :
    ‖∑ k ∈ Finset.range (q + 1), (q.choose k : ℂ) * f k * g (q-k)‖ ≤
      A * (B+B)^q := by
  calc
    _ ≤ ∑ k ∈ Finset.range (q+1), ‖(q.choose k : ℂ) * f k * g (q-k)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (q+1), A * (B^k * B^(q-k) * (q.choose k : ℝ)) := by
      apply Finset.sum_le_sum
      intro k hk
      have hfk := hf k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
      have hgk := hg (q-k) (Nat.sub_le q k)
      have hprod := mul_le_mul hfk hgk (norm_nonneg _) ((norm_nonneg _).trans hfk)
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      calc
        _ = (q.choose k : ℝ) * (‖f k‖ * ‖g (q-k)‖) := by ring
        _ ≤ (q.choose k : ℝ) * ((A*B^k) * B^(q-k)) :=
          mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
        _ = _ := by ring
    _ = A * (B+B)^q := by rw [← Finset.mul_sum, add_pow]

end Q484.PackSeven
