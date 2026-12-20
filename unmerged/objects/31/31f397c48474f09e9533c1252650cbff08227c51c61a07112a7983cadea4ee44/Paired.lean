import Q484.Criterion.SingleEmbedding

namespace Q484.ExtensionsFull
open Q484.Criterion Module
open scoped Classical

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Algebra F K] [FiniteDimensional F K] [Algebra F ℂ]

/-- Both representatives of each complex place are counted, even if
the extension of number fields is not normal. -/
theorem paired_count (i : F) (hi : i ^ 2 = -1) :
    (Finset.univ.filter (pairedProlongation (F := K) F)).card =
      2 * finrank F K := by
  have h := pairedProlongation_sum (F := K) i hi (fun _ => (1 : ℕ))
  simpa only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
    AlgHom.card, show (1 : ℕ) + 1 = 2 from rfl, Nat.mul_comm] using h

theorem paired_weight (i : F) (hi : i ^ 2 = -1) {threshold : ℝ}
    (h : threshold * (finrank ℚ F : ℝ) ≤ 2) :
    threshold * (finrank ℚ K : ℝ) ≤
      ((Finset.univ.filter (pairedProlongation (F := K) F)).card : ℝ) := by
  rw [paired_count i hi, ← finrank_mul_finrank ℚ F K, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_ofNat, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

end Q484.ExtensionsFull
