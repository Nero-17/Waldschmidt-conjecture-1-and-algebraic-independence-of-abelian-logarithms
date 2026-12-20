import Q484.JointCrystal.ManyArithmeticFinalSlot
import Q484.HeightComplex.GridNodeMass

namespace Q484.JointCrystal
open Q484.Signed.Direct Q484.HeightGrid Q484.Smooth Q484.Crystal MvPolynomial
open scoped Classical
variable {F X I J S : Type} [Field F] [CharZero F] [Fintype X]
  [Fintype I] [Fintype J] [Fintype S]

theorem signed_corrected_mass (σ : F →ₐ[ℚ] ℂ)
    (P : Matrix X X (MvPolynomial (FinalParam I J S) F))
    (right lift : Matrix X X F) (i : X) :
    ∑ j, nodeMass σ 1 (rename signedSlot ((P * right.map (C : F →+* MvPolynomial (FinalParam I J S) F) + lift.map (C : F →+* MvPolynomial (FinalParam I J S) F)) i j)) ≤
      (∑ k, nodeMass σ 1 (rename signedSlot (P i k)) * ∑ j, ‖σ (right k j)‖) +
        ∑ j, ‖σ (lift i j)‖ := by
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, map_add, map_sum, map_mul, rename_C]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun k j => nodeMass σ 1 (rename signedSlot (P i k)) * ‖σ (right k j)‖),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [gridNodeSimplex, map_add, map_sum]
  refine (simplexMass_add _ _).trans (add_le_add ?_ ?_)
  · refine (simplexMass_sum _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [← gridNodeSimplex]
    exact (gridNodeMul _ _ _).trans (mul_le_mul_of_nonneg_left (gridNodeConst _ _) (nodeMass_pos₀ _ _ _))
  · rw [← gridNodeSimplex]
    exact gridNodeConst _ _

theorem signed_corrected_row (σ : F →ₐ[ℚ] ℂ)
    (P : Matrix X X (MvPolynomial (FinalParam I J S) F))
    (right lift : Matrix X X F) (i : X) {A B L : ℝ} (hb : 0 ≤ B)
    (hp : ∑ k, nodeMass σ 1 (rename signedSlot (P i k)) ≤ A)
    (hr : ∀ k, ∑ j, ‖σ (right k j)‖ ≤ B)
    (hl : ∑ j, ‖σ (lift i j)‖ ≤ L) :
    ∑ j, nodeMass σ 1 (rename signedSlot ((P * right.map (C : F →+* MvPolynomial (FinalParam I J S) F) + lift.map (C : F →+* MvPolynomial (FinalParam I J S) F)) i j)) ≤ A*B+L := by
  refine (signed_corrected_mass σ P right lift i).trans (add_le_add ?_ hl)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hp hb)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hr k) (nodeMass_pos₀ _ _ _)

#print axioms signed_corrected_mass
#print axioms signed_corrected_row
end Q484.JointCrystal
