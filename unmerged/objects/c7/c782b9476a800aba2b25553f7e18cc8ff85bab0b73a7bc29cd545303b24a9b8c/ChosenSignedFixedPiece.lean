import Q484.HeightFull.ChosenSignedFixedRows
import Q484.HeightFull.ChosenSignedFixedProduct
import Q484.HeightFull.ChosenSignedPsiMarked
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal Q484.JointCrystal Q484.Mixed Q484.Smooth Q484.Arch MvPolynomial
open scoped Classical
set_option maxHeartbeats 1800000
variable {F Y I J₀ S : Type} [Field F] [CharZero F] [DecidableEq Y] [Fintype Y] {n J : ℕ}

theorem finalJetFixed_piece_row (σ : F →ₐ[ℚ] ℂ)
    (P : Matrix (JetIndex n J × Y) (JetIndex n J × Y) (MvPolynomial (FinalParam I J₀ S) F))
    (fixed : Y → MvPowerSeries (Fin n) F) (a : JetIndex n J × Y) {R A B : ℝ}
    (hj : (J:ℝ)+1 ≤ (2:ℝ)^R)
    (hp : ∑ b, nodeMass σ 1 (rename signedSlot (P a b)) ≤ (2:ℝ)^A)
    (hfixed : ∀ y (k : Fin n → ℕ), (∑ i, k i) ≤ J →
      ‖σ (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k) (fixed y))‖ ≤ (2:ℝ)^B) :
    let Q := productJet J (fun y k => MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k) (fixed y))
    ∑ b, nodeMass σ 1 (rename signedSlot ((P * Q.map (C : F →+* MvPolynomial (FinalParam I J₀ S) F)) a b)) ≤ (2:ℝ)^(A+((n:ℝ)*R+B)) := by
  intro Q
  have h₂ : (0:ℝ) < 2 := by norm_num
  have eq : (P * Q.map (C : F →+* MvPolynomial (FinalParam I J₀ S) F)).map (rename signedSlot) =
      P.map (rename signedSlot) * Q.map (C : F →+* MvPolynomial (SignedSlot I J₀ S) F) := by
    ext i j : 1
    simp only [Matrix.map_apply,Matrix.mul_apply,map_sum,map_mul,rename_C]
  change ∑ b, nodeMass σ 1 (((P * Q.map (C : F →+* MvPolynomial (FinalParam I J₀ S) F)).map (rename signedSlot)) a b) ≤ _
  rw [eq, Real.rpow_add h₂,Real.rpow_add h₂]
  refine signed_row_mul σ _ _ a (by positivity) hp ?_
  intro i
  have hcard : (Fintype.card (JetIndex n J) : ℝ) ≤ (2:ℝ)^((n:ℝ)*R) := by
    rw [mul_comm (n:ℝ) R, Real.rpow_mul_natCast h₂.le]
    exact (show (Fintype.card (JetIndex n J) : ℝ) ≤ (J:ℝ)^n by exact_mod_cast jetIndex_card_le_pow n J).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_trans (by linarith) hj) n)
  refine le_trans (b:=∑ j, ‖σ (Q i j)‖) (Finset.sum_le_sum fun j _ => gridNodeConst σ _) ?_
  refine le_trans (fixed_product_row_abs σ fixed i ((2:ℝ)^B) ?_)
    (mul_le_mul_of_nonneg_right hcard (by positivity))
  intro b
  simp only [productJet, shiftedJet, Matrix.of_apply, globalJetOrder, Equiv.coe_fn_mk, Equiv.Perm.one_apply]
  by_cases h : i.2 = b.2 ∧ b.1.val ≤ i.1.val
  · simp only [h, if_true]
    apply hfixed
    exact (Finset.sum_le_sum (fun t _ => Nat.sub_le (i.1.val t) (b.1.val t))).trans
      ((Nat.le_succ _).trans i.1.property)
  · simp only [h, if_false,map_zero,norm_zero]; positivity
#print axioms finalJetFixed_piece_row
end Q484.Signed.Direct
