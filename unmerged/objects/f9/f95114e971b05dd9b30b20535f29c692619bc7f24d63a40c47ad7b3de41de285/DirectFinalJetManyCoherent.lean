import Q484.SignedFull.DirectFinalJetManyReference

namespace Q484.Signed.Direct
open Q484.JointCrystal Q484.Crystal Q484.CrystalFull Q484.Criterion Q484.Tensor Q484.Readout Matrix
variable {S K : Type} [Field K] {N : ℕ}

theorem finalJetManyCoherent (base : ManyNode S N) (U : ManyNode S N → S → Frame K) :
    (∃ B : S → Frame K, (∀ s, (B s).det = 1) ∧
      ∀ a, U a = fun s => (B s)⁻¹ * manyNodeMatrix K a s) ↔
    (∀ s, (U base s).det = 1) ∧
      ∀ a s, U a s = U base s * (manyNodeMatrix K base s)⁻¹ * manyNodeMatrix K a s := by
  have cancel (B : S → Frame K) (s : S) :
      (B s)⁻¹ * manyNodeMatrix K base s * (manyNodeMatrix K base s)⁻¹ = (B s)⁻¹ := by
    rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (by rw [manyNodeMatrix_det]; exact isUnit_one),
      Matrix.mul_one]
  constructor
  · rintro ⟨B,hb,he⟩
    constructor
    · intro s
      rw [he base]
      simp [det_mul,det_nonsing_inv,hb,manyNodeMatrix_det]
    · intro a s
      rw [he a,he base]
      exact congrArg (fun M => M * manyNodeMatrix K a s) (cancel B s).symm
  · rintro ⟨hd,he⟩
    obtain ⟨B,hb,hbase⟩ := finalJetManyReference base (U base) hd
    refine ⟨B,hb,fun a => ?_⟩
    funext s
    rw [he a s,hbase]
    exact congrArg (fun M => M * manyNodeMatrix K a s) (cancel B s)

#print axioms finalJetManyCoherent
end Q484.Signed.Direct
