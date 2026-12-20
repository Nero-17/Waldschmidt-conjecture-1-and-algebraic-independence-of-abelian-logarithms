import Q484.HeightComplex.GridNodeMass
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Smooth MvPolynomial
variable {F V W X Y Z : Type} [Field F] [CharZero F] [Fintype X] [Fintype Y] [Fintype Z]

theorem signed_row_mul (σ : F →ₐ[ℚ] ℂ) (A : Matrix W X (MvPolynomial V F))
    (B : Matrix X Y (MvPolynomial V F)) (i : W) {a b : ℝ}
    (hb : 0 ≤ b) (hA : ∑ k, nodeMass σ 1 (A i k) ≤ a)
    (hB : ∀ k, ∑ j, nodeMass σ 1 (B k j) ≤ b) :
    ∑ j, nodeMass σ 1 ((A * B) i j) ≤ a * b := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hA hb)
  rw [Finset.sum_mul]
  refine le_trans (b := ∑ j, ∑ k, nodeMass σ 1 (A i k) * nodeMass σ 1 (B k j)) ?_ ?_
  · refine Finset.sum_le_sum fun j _ => ?_
    rw [Matrix.mul_apply, gridNodeSimplex, map_sum]
    refine (simplexMass_sum _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [← gridNodeSimplex]
    exact gridNodeMul σ _ _
  · rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hB k) (nodeMass_pos₀ _ _ _)

theorem signed_fixed_rows (σ : F →ₐ[ℚ] ℂ) (A : Matrix W X (MvPolynomial V F))
    (B : Matrix X Y (MvPolynomial V F)) (C : Matrix Y Z (MvPolynomial V F))
    (i : W) {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hA : ∑ k, nodeMass σ 1 (A i k) ≤ a)
    (hB : ∀ k, ∑ j, nodeMass σ 1 (B k j) ≤ b)
    (hC : ∀ j, ∑ l, nodeMass σ 1 (C j l) ≤ c) :
    ∑ l, nodeMass σ 1 ((A * B * C) i l) ≤ a * b * c :=
  signed_row_mul σ (A * B) C i hc (signed_row_mul σ A B i hb hA hB) hC

#print axioms signed_row_mul
#print axioms signed_fixed_rows
end Q484.Signed.Direct
