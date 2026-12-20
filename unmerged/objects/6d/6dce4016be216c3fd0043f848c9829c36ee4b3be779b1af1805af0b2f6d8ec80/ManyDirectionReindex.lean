import Q484.JointCrystal.ManyArithmetic
namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull Q484.Readout Matrix
noncomputable section
variable {σ K : Type} [Fintype σ] [DecidableEq σ] [Field K] {d : ℕ}
    (h : Fin d ≃ Letter σ)

theorem manyReindexMulVec (A : Matrix (Letter σ) (Letter σ) K) (v : Letter σ → K) :
    A.submatrix h h *ᵥ (v ∘ h) = (A *ᵥ v) ∘ h := by
  funext i
  exact Fintype.sum_equiv h (fun j => A (h i) (h j) * v (h j))
    (fun j => A (h i) j * v j) (fun _ => rfl)

theorem manyDirectionReindex (U : Frame ℂ) (B : σ → Frame ℂ) :
    (manyPeriodBlock σ U).submatrix h h *ᵥ
      ((manyJetBlock B).submatrix h h *ᵥ (manyDirection σ ℂ ∘ h)) =
      pairEntry U (fun s => U * B s) ∘ h := by
  rw [manyReindexMulVec, manyReindexMulVec, manyDirection_image]

theorem manyPureReindex (k : ℕ) (v : Letter σ → K) (w : Fin k → Fin d) :
    pureCoordinates k (v ∘ h) w = pureCoordinates k v (h ∘ w) := rfl

theorem manyJetPureReindex (k : ℕ) (U : Frame ℂ) (B : σ → Frame ℂ) (w : Fin k → Fin d) :
    pureCoordinates k (((manyPeriodBlock σ U).submatrix h h * (manyJetBlock B).submatrix h h)
      *ᵥ (manyDirection σ ℂ ∘ h)) w =
      pureCoordinates k (pairEntry U (fun s => U * B s)) (h ∘ w) := by
  rw [← Matrix.mulVec_mulVec, manyDirectionReindex, manyPureReindex]

#print axioms manyJetPureReindex
end
end Q484.JointCrystal

