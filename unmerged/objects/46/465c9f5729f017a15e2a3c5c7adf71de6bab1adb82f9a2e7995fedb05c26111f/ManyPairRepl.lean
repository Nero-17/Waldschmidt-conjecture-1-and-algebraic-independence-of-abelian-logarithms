import Q484.JointCrystal.ManyPairSymbolicMoving
import Q484.MixedFull.ProductJet
import Q484.HeightFull.ChosenMaskedPrices
namespace Q484.JointCrystal
open Q484.Local Q484.Mixed Q484.Smooth Q484.Arch Q484.Signed.Direct Q484.HeightGrid Q484.Readout MvPolynomial
open scoped Classical
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency true
variable {F V : Type} [Field F] [NumberField F] {Y₀ : Type} [DecidableEq Y₀] [Fintype Y₀]

theorem manyPairRepl (a : Matrix Y₀ Y₀ (MvPolynomial V F))
    (π : Equiv.Perm (Y₀)) (mask : Finset (Y₀))
    (corr lift : Matrix (Y₀) (Y₀) F)
    (σ : F →ₐ[ℚ] ℂ) {D : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hp : ∀ y k, (a y k).totalDegree ≤ D ∧ nodeMass σ 1 (a y k) ≤ B)
    (hc : ∀ i j, ‖σ (corr i j)‖ ≤ B)
    (hl : ∀ i j, ‖σ (lift i j)‖ ≤ B) :
    let repl := eraseRows mask (waveShear π a) *
      (waveShear π corr).map (C : F →+* MvPolynomial V F) + lift.map C
    let Y := (Fintype.card (Y₀):ℝ)
    (∀ i j, (repl i j).totalDegree ≤ D) ∧
      ∀ i, ∑ j, nodeMass σ 1 (repl i j) ≤ Y*(Y*(B*B)+B) := by
  intro repl Y
  let A := eraseRows mask (waveShear π a)
  have ha (i j) : (A i j).totalDegree ≤ D ∧ nodeMass σ 1 (A i j) ≤ B := by
    by_cases hi : i ∈ mask
    · simp [A,eraseRows,hi,nodeMass,hB]
    · simp only [A,eraseRows,Matrix.of_apply,if_neg hi,waveShear,Matrix.submatrix_apply]
      exact hp _ _
  constructor
  · intro i j
    rw [show repl = A * (waveShear π corr).map (C : F →+* MvPolynomial V F) + lift.map C from rfl,
      Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply]
    refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
    apply totalDegree_finsetSum_le
    intro k _
    refine (totalDegree_mul _ _).trans ?_
    rw [Matrix.map_apply,totalDegree_C,add_zero]
    exact (ha _ _).1
  · intro i
    refine le_trans (b := ∑ _j : Y₀, (Y*(B*B)+B)) (Finset.sum_le_sum ?_) (by simp only [Y,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,le_refl])
    intro j _
    rw [show repl = A * (waveShear π corr).map (C : F →+* MvPolynomial V F) + lift.map C from rfl,
      Matrix.add_apply,Matrix.mul_apply,Matrix.map_apply,gridNodeSimplex,map_add,map_sum]
    refine (simplexMass_add _ _).trans (add_le_add ?_ ?_)
    · refine le_trans (b := ∑ _k : Y₀, B*B) ((simplexMass_sum _ _).trans (Finset.sum_le_sum ?_)) (by simp only [Y,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,le_refl])
      intro k _
      rw [← gridNodeSimplex,Matrix.map_apply]
      exact (gridNodeMul _ _ _).trans (mul_le_mul (ha i k).2
        ((gridNodeConst _ _).trans (hc _ _)) (nodeMass_pos₀ _ _ _) hB)
    · rw [← gridNodeSimplex]
      exact (gridNodeConst _ _).trans (hl i j)

#print axioms manyPairRepl
end Q484.JointCrystal
