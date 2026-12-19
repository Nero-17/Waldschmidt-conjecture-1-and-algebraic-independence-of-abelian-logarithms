import Q484.JointCrystal.ManyNode

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull
noncomputable section
variable {σ : Type} [DecidableEq σ] [Fintype σ] {D : ℕ}

theorem manyNode_word_cast {R : Type} [Field R] {h : ℕ}
    (y : ManyNode σ D) (i j : Words σ h) :
    (wordBlock (R := ℤ) (manyNodeBlock y) i j : R) =
      wordBlock (fun s : Option σ => s.elim (1 : Frame R) (manyNodeMatrix R y)) i j := by
  unfold wordBlock
  rw [Int.cast_prod]
  apply Finset.prod_congr rfl
  intro t _
  unfold wholeBlock
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro k _
  split
  · exact manyNodeBlock_cast _ _ _ _
  · exact Int.cast_zero

theorem manyNode_entry_action (F : Frame ℂ) (A B : σ → Frame ℂ) (i : Letter σ) :
    pairEntry F (fun s => A s * B s) i =
      ∑ j, wholeBlock (fun s : Option σ => s.elim (1 : Frame ℂ) B) i j * pairEntry F A j := by
  simp only [wholeBlock, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq', Finset.mem_univ,if_true]
  rcases i with ⟨_|r,u,v⟩
  · simp [pairEntry,Matrix.one_apply]
  · simp [pairEntry,Matrix.mul_apply,mul_comm]

theorem manyNode_action (h : ℕ) (F : Frame ℂ) (A : σ → Frame ℂ) (y : ManyNode σ D) :
    pairColumn h F (fun s => A s * manyNodeMatrix ℂ y s) =
      fun i => ∑ j, (wordBlock (R := ℤ) (manyNodeBlock y) i j : ℂ) * pairColumn h F A j := by
  funext i
  simp only [manyNode_word_cast]
  simp only [pairColumn,manyNode_entry_action,wordBlock,Fintype.prod_sum,
    Finset.prod_mul_distrib]

end
end Q484.JointCrystal
