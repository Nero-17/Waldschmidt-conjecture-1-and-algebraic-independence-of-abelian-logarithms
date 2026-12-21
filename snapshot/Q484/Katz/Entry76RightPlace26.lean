import Q484.Katz.Entry76RightBudget26
namespace Q484.Katz
open MvPolynomial
theorem right_mul_translate_map_budget25
    {X K L ι κ : Type*} [CommRing K] [CommRing L]
    [Fintype ι] [DecidableEq X]
    (σ : K →+* L)
    (P : ι → MvPolynomial X K) (A : Matrix ι κ K)
    (b : κ → K) (j : κ)
    (B D R : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D) (hR : 1 ≤ R)
    (hP : ∀ i, ((P i).support.card : ℝ) ≤ (2 : ℝ) ^ (B * R))
    (hι : (Fintype.card ι : ℝ) + 1 ≤ (2 : ℝ) ^ (D * R)) :
    ((MvPolynomial.map σ
      ((∑ i, P i * C (A i j)) + C (b j))).support.card : ℝ) ≤
      (2 : ℝ) ^ ((B + D) * R) ∧
    ((MvPolynomial.map σ
      ((∑ i, P i * C (A i j)) + C (b j))).support.card : ℝ) ≤
      (2 : ℝ) ^ ((B + D) * R ^ 2) := by
  classical
  have hsub :
      (MvPolynomial.map σ
        ((∑ i, P i * C (A i j)) + C (b j))).support ⊆
        ((∑ i, P i * C (A i j)) + C (b j)).support := by
    intro d hd
    apply mem_support_iff.mpr
    intro hz
    apply mem_support_iff.mp hd
    rw [MvPolynomial.coeff_map, hz, map_zero]
  have hcard :
      ((MvPolynomial.map σ
        ((∑ i, P i * C (A i j)) + C (b j))).support.card : ℝ) ≤
        (((∑ i, P i * C (A i j)) + C (b j)).support.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  obtain ⟨hlin, hsq⟩ :=
    right_mul_translate_budget25 P A b j B D R hB hD hR hP hι
  exact ⟨hcard.trans hlin, hcard.trans hsq⟩
#print axioms right_mul_translate_map_budget25
end Q484.Katz
