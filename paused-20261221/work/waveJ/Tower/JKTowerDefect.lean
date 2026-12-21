import Q484.SignedFull.SingleTowerLift43

namespace Q484.CompareFull.Split

theorem towerDeletedColumnsBudget {I F : Type} [Fintype I] [DecidableEq I] [Field F]
    (T : Matrix I I F) (deleted : Finset I)
    (fixed : ∀ i j, j ∉ deleted → T i j = (1 : Matrix I I F) i j)
    (R : ℝ) (hr : 8 ≤ R) (s : ℕ)
    (budget : (deleted.card : ℝ) * R^31 ≤ (Fintype.card I : ℝ) * (2*(s:ℝ))) :
    ((1-T).rank : ℝ) * R^31 ≤ (Fintype.card I : ℝ) * (2*(s:ℝ)) := by
  let A : Matrix I ↥deleted F := Matrix.of fun i k => (1-T) i k.val
  let B : Matrix ↥deleted I F := Matrix.of fun k j => if k.val = j then 1 else 0
  have fac : 1-T = A * B := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hj : j ∈ deleted
    · rw [Finset.sum_eq_single (⟨j,hj⟩ : ↥deleted)]
      · simp [A,B]
      · intro k _ hk
        have ne : k.val ≠ j := fun e => hk (Subtype.ext e)
        simp [B,ne]
      · simp
    · rw [Finset.sum_eq_zero]
      · exact sub_eq_zero.mpr (fixed i j hj).symm
      · intro k _
        have ne : k.val ≠ j := fun e => hj (e ▸ k.property)
        simp [B,ne]
  have h : (1-T).rank ≤ deleted.card := by
    rw [fac]
    exact (Matrix.rank_mul_le_left A B).trans
      ((Matrix.rank_le_card_width A).trans (le_of_eq (Fintype.card_coe deleted)))
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h)
    (pow_nonneg (by linarith : 0 ≤ R) 31)).trans budget

theorem towerRowColumnBudgets {I F : Type} [Fintype I] [DecidableEq I] [Field F]
    (U T : Matrix I I F) (rows cols : Finset I)
    (hu : ∀ i j, i ∉ rows → U i j = (1 : Matrix I I F) i j)
    (ht : ∀ i j, j ∉ cols → T i j = (1 : Matrix I I F) i j)
    (R : ℝ) (hr : 8 ≤ R) (c s : ℕ)
    (bu : (rows.card : ℝ) * R^31 ≤ (Fintype.card I : ℝ) * (2*(c:ℝ)))
    (bt : (cols.card : ℝ) * R^31 ≤ (Fintype.card I : ℝ) * (2*(s:ℝ))) :
    ((1-U).rank : ℝ) * R^31 ≤ (Fintype.card I : ℝ) * (2*(c:ℝ)) ∧
    ((1-T).rank : ℝ) * R^31 ≤ (Fintype.card I : ℝ) * (2*(s:ℝ)) := by
  refine ⟨?_, towerDeletedColumnsBudget T cols ht R hr s bt⟩
  have h := towerDeletedColumnsBudget U.transpose rows (fun i j hj => by
    change U j i = _
    rw [hu j i hj]
    simp [Matrix.one_apply, eq_comm]) R hr c bu
  rw [← Matrix.rank_transpose (1-U), Matrix.transpose_sub, Matrix.transpose_one]
  exact h

end Q484.CompareFull.Split
