import Q484.JointCrystal.ManyArithmeticBlock
namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull Matrix
variable {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℕ}
theorem pairDirectionCommonN7 (ix : Fin d ≃ Letter ι) (U : Frame ℂ) (B : ι → Frame ℂ) :
    (manyPeriodBlock ι U).submatrix ix ix *ᵥ
      ((manyJetBlock B).submatrix ix ix *ᵥ (manyDirection ι ℂ ∘ ix)) =
    pairEntry U (fun s => U * B s) ∘ ix := by
  have move (M : Matrix (Letter ι) (Letter ι) ℂ) (x : Letter ι → ℂ) :
      M.submatrix ix ix *ᵥ (x ∘ ix) = (M *ᵥ x) ∘ ix := by
    funext i
    exact Equiv.sum_comp ix (fun j => M (ix i) j * x j)
  rw [move,move,manyDirection_image]
#print axioms pairDirectionCommonN7
end Q484.JointCrystal
