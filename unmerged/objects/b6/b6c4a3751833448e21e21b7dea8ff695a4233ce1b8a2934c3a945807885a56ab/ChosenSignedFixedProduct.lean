import Q484.MixedFull.ProductJet
import Q484.HeightGrid.ArchNodes

namespace Q484.Signed.Direct
open Q484.Mixed Q484.Smooth Q484.Arch Q484.HeightGrid MvPolynomial
variable {U V F Y : Type} [Field F] [CharZero F] [Fintype Y] [DecidableEq Y] {n J : ℕ}

theorem fixed_product_row (σ : F →ₐ[ℚ] ℂ)
    (coeffs : Y → (Fin n → ℕ) → MvPolynomial U F)
    (a : JetIndex n J × Y) (H : ℝ)
    (hb : ∀ b, nodeMass σ 1 (productJet J coeffs a b) ≤ H) :
    (∑ b, nodeMass σ 1 (productJet J coeffs a b)) ≤
      (Fintype.card (JetIndex n J) : ℝ)*H := by
  rw [Fintype.sum_prod_type, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [Finset.sum_eq_single a.2]
  · exact hb (b,a.2)
  · intro y _ hy
    have hz : productJet J coeffs a (b,y) = 0 := by
      simp [productJet,shiftedJet,globalJetOrder,Ne.symm hy]
    simp [hz,nodeMass]
  · simp

theorem fixed_product_row_rename (σ : F →ₐ[ℚ] ℂ) (idx : U → V)
    (coeffs : Y → (Fin n → ℕ) → MvPolynomial U F)
    (a : JetIndex n J × Y) (H : ℝ)
    (hb : ∀ b, nodeMass σ 1 (rename idx (productJet J coeffs a b)) ≤ H) :
    (∑ b, nodeMass σ 1 (rename idx (productJet J coeffs a b))) ≤
      (Fintype.card (JetIndex n J) : ℝ)*H := by
  rw [Fintype.sum_prod_type, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [Finset.sum_eq_single a.2]
  · exact hb (b,a.2)
  · intro y _ hy
    have hz : productJet J coeffs a (b,y) = 0 := by
      simp [productJet,shiftedJet,globalJetOrder,Ne.symm hy]
    simp [hz,nodeMass]
  · simp

#print axioms fixed_product_row
#print axioms fixed_product_row_rename
theorem fixed_product_row_abs (σ : F →ₐ[ℚ] ℂ) (fixed : Y → MvPowerSeries (Fin n) F)
    (a : JetIndex n J × Y) (H : ℝ)
    (hb : ∀ b, ‖σ (productJet J (fun t k =>
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k) (fixed t)) a b)‖ ≤ H) :
    (∑ b, ‖σ (productJet J (fun t k =>
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k) (fixed t)) a b)‖) ≤
      (Fintype.card (JetIndex n J) : ℝ)*H := by
  rw [Fintype.sum_prod_type, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [Finset.sum_eq_single a.2]
  · exact hb (b,a.2)
  · intro y _ hy
    simp [productJet,shiftedJet,globalJetOrder,Ne.symm hy]
  · simp

#print axioms fixed_product_row_abs
end Q484.Signed.Direct

