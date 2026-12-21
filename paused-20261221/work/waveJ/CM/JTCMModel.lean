import Mathlib

namespace Q484.JointCrystal

variable {K : Type*} [Field K]

theorem cm_antidiagonal_range {A : Type*} [AddCommMonoid A]
    (n : ℕ) (f : ℕ × ℕ → A) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, f p) =
    ∑ i ∈ Finset.range (n+1), f (i,n-i) := by
  symm
  refine Finset.sum_bij (fun i _ => (i,n-i)) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_sub_of_le (Nat.le_of_lt_succ hi))
  · intro i _ j _ e
    exact congrArg Prod.fst e
  · rintro ⟨i,j⟩ hij
    have h : i+j = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    exact ⟨i, Finset.mem_range.mpr (by omega), Prod.ext rfl (show n-i = j by omega)⟩
  · intro i _
    rfl

/-- Cancel the common formal factor before specializing the addition graph.
Its constant term may vanish. -/
theorem cm_formal_cross_coeff (s a b c d : PowerSeries K)
    (hs : s ≠ 0) (graph : s * (a * d) = s * (c * b)) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1),
      PowerSeries.coeff i a * PowerSeries.coeff (k - i) d) =
    ∑ i ∈ Finset.range (k + 1),
      PowerSeries.coeff i c * PowerSeries.coeff (k - i) b := by
  have h := congrArg (fun p : PowerSeries K => PowerSeries.coeff k p)
    (mul_left_cancel₀ hs graph)
  simpa only [PowerSeries.coeff_mul, cm_antidiagonal_range] using h

theorem cm_formal_cross_triangle {F : Type*} [Field F] (σ : K →+* F)
    (s a b c d : PowerSeries K) (hs : s ≠ 0)
    (graph : s * (a * d) = s * (c * b)) (q : F) (n : ℕ) :
    (∑ k ∈ Finset.range n, (∑ i ∈ Finset.range (k + 1),
      σ (PowerSeries.coeff i a) * σ (PowerSeries.coeff (k - i) d)) * q ^ k) =
    ∑ k ∈ Finset.range n, (∑ i ∈ Finset.range (k + 1),
      σ (PowerSeries.coeff i c) * σ (PowerSeries.coeff (k - i) b)) * q ^ k := by
  refine Finset.sum_congr rfl fun k _ => ?_
  exact congrArg (fun t : F => t * q ^ k)
    (by simpa only [map_sum, map_mul] using
      congrArg σ (cm_formal_cross_coeff s a b c d hs graph k))

end Q484.JointCrystal


