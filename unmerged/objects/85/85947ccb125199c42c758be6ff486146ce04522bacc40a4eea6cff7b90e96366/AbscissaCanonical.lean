import Mathlib

namespace Q484.HeightFull

theorem abscissaCanonical {G : Type*} [AddCommGroup G] (H : G → ℝ)
    (nonneg : ∀ x, 0 ≤ H x)
    (scale : ∀ (n : ℕ) x, H (n • x) = (n : ℝ)^2 * H x)
    (parallelogram : ∀ x y, H (x+y) + H (x-y) = 2*H x + 2*H y)
    {P R : G} (D : G) {N j : ℕ} (hN : 0 < N) (hj : j ≤ N)
    (rel : N • P = j • R) :
    H P ≤ H R ∧ H (P+D) ≤ 2*H R + 2*H D ∧ H (P-D) ≤ 2*H R + 2*H D := by
  have h : H P ≤ H R := by
    apply le_of_mul_le_mul_left _ (show 0 < (N : ℝ)^2 by positivity)
    calc
      (N : ℝ)^2 * H P = (j : ℝ)^2 * H R := by rw [← scale, rel, scale]
      _ ≤ (N : ℝ)^2 * H R := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hj) 2) (nonneg R)
  refine ⟨h, ?_, ?_⟩
  · linarith only [h, parallelogram P D, nonneg (P-D)]
  · linarith only [h, parallelogram P D, nonneg (P+D)]

end Q484.HeightFull

#print axioms Q484.HeightFull.abscissaCanonical
