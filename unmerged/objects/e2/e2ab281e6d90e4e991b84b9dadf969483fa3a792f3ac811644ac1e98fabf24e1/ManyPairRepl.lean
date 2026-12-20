import Q484.JointCrystal.ManyPairSymbolicMoving
import Q484.MixedFull.ProductJet
import Q484.HeightFull.ChosenMaskedPrices
namespace Q484.JointCrystal
open Q484.Local Q484.Mixed Q484.Smooth Q484.Arch Q484.Signed.Direct Q484.HeightGrid Q484.Readout MvPolynomial
open scoped Classical
set_option maxHeartbeats 2600000
variable {F G V : Type} [Field F] [NumberField F] [DecidableEq G] [Fintype G] {d J : ℕ}

theorem manyPairRepl (a : G → (Fin d → ℕ) → MvPolynomial V F)
    (π : Equiv.Perm (JetIndex d J × G)) (mask : Finset (JetIndex d J × G))
    (corr lift : Matrix (JetIndex d J × G) (JetIndex d J × G) F)
    (σ : F →ₐ[ℚ] ℂ) {D : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hp : ∀ y k, (∑ t, k t) ≤ J → (a y k).totalDegree ≤ D ∧ nodeMass σ 1 (a y k) ≤ B)
    (hc : ∀ i j, ‖σ (corr i j)‖ ≤ B)
    (hl : ∀ i j, ‖σ (lift i j)‖ ≤ B) :
    let repl := eraseRows mask (waveShear π (productJet J a)) *
      (waveShear π corr).map (C : F →+* MvPolynomial V F) + lift.map C
    let Y := (Fintype.card (JetIndex d J × G):ℝ)
    (∀ i j, (repl i j).totalDegree ≤ D) ∧
      ∀ i, ∑ j, nodeMass σ 1 (repl i j) ≤ Y*(Y*(B*B)+B) := by
  intro repl Y
  let A := eraseRows mask (waveShear π (productJet J a))
  have hm (i j : JetIndex d J × G) : nodeMass σ 1 (productJet J a i j) ≤ B := by
    simp only [productJet, shiftedJet, Matrix.of_apply, globalJetOrder, Equiv.coe_fn_mk]
    split
    · refine (hp _ _ ?_).2
      refine (Finset.sum_le_sum (fun t _ => Nat.sub_le (i.1.val t) (j.1.val t))).trans ?_
      exact (Nat.le_succ _).trans i.1.property
    · simpa [nodeMass] using hB
  have ha (i j) : (A i j).totalDegree ≤ D ∧ nodeMass σ 1 (A i j) ≤ B := by
    by_cases hi : i ∈ mask
    · simp [A,eraseRows,hi,nodeMass,hB]
    · simp only [A,eraseRows,Matrix.of_apply,if_neg hi,waveShear,Matrix.submatrix_apply]
      exact ⟨productJet_degree a D (fun y k h => (hp y k h).1) _ _,hm _ _⟩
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
    unfold Y
    rw [← Finset.card_univ,← nsmul_eq_mul,← Finset.sum_const]
    refine Finset.sum_le_sum fun j _ => ?_
    change nodeMass σ 1 ((A * (waveShear π corr).map (C : F →+* MvPolynomial V F) + lift.map C) i j) ≤ _
    rw [Matrix.add_apply,Matrix.mul_apply,Matrix.map_apply,gridNodeSimplex,map_add,map_sum]
    refine (simplexMass_add _ _).trans (add_le_add ?_ ?_)
    · rw [← Finset.card_univ,← nsmul_eq_mul,← Finset.sum_const]
      refine (simplexMass_sum _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [← gridNodeSimplex,Matrix.map_apply]
      exact (gridNodeMul _ _ _).trans (mul_le_mul (ha i k).2
        ((gridNodeC _ _).trans (hc _ _)) (nodeMass_pos₀ _ _ _) hB)
    · rw [← gridNodeSimplex]
      exact (gridNodeC _ _).trans (hl i j)

#print axioms manyPairRepl
end Q484.JointCrystal
