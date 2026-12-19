import Q484.Katz.Entry76RightSupport26
namespace Q484.Katz
open MvPolynomial
theorem right_mul_translate_budget25
    {σ K ι κ : Type*} [CommRing K] [Fintype ι] [DecidableEq σ]
    (P : ι → MvPolynomial σ K) (A : Matrix ι κ K)
    (b : κ → K) (j : κ)
    (B D R : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D) (hR : 1 ≤ R)
    (hP : ∀ i, ((P i).support.card : ℝ) ≤ (2 : ℝ) ^ (B * R))
    (hι : (Fintype.card ι : ℝ) + 1 ≤ (2 : ℝ) ^ (D * R)) :
    (((∑ i, P i * C (A i j)) + C (b j)).support.card : ℝ) ≤
      (2 : ℝ) ^ ((B + D) * R) ∧
    (((∑ i, P i * C (A i j)) + C (b j)).support.card : ℝ) ≤
      (2 : ℝ) ^ ((B + D) * R ^ 2) := by
  classical
  have hR0 : 0 ≤ R := le_trans zero_le_one hR
  have hone : (1 : ℝ) ≤ (2 : ℝ) ^ (B * R) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg hB hR0)
  have hlin :
      (((∑ i, P i * C (A i j)) + C (b j)).support.card : ℝ) ≤
        (2 : ℝ) ^ ((B + D) * R) := by
    calc
      _ ≤ 1 + ∑ i, ((P i).support.card : ℝ) := by
        exact_mod_cast right_mul_translate_card25 P A b j
      _ ≤ (2 : ℝ) ^ (B * R) + ∑ _i : ι, (2 : ℝ) ^ (B * R) :=
        add_le_add hone (Finset.sum_le_sum fun i _ => hP i)
      _ = ((Fintype.card ι : ℝ) + 1) * (2 : ℝ) ^ (B * R) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
      _ ≤ (2 : ℝ) ^ (D * R) * (2 : ℝ) ^ (B * R) :=
        mul_le_mul_of_nonneg_right hι (by positivity)
      _ = (2 : ℝ) ^ ((B + D) * R) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring
  refine ⟨hlin, hlin.trans ?_⟩
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (add_nonneg hB hD)
  simpa only [pow_two, mul_one] using (mul_le_mul_of_nonneg_left hR hR0)
#print axioms right_mul_translate_budget25
end Q484.Katz
