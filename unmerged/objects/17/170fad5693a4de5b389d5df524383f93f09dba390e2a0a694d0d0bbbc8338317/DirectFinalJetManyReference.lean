import Q484.SignedFull.DirectFinalJetSignedPoint

namespace Q484.Signed.Direct
open Q484.JointCrystal Q484.Crystal Q484.CrystalFull Q484.Criterion Q484.Tensor Q484.Readout Matrix
variable {S K : Type} [Field K] {N : ℕ}

theorem finalJetManyReference (node : ManyNode S N) (U : S → Frame K)
    (hu : ∀ s, (U s).det = 1) :
    ∃ B : S → Frame K, (∀ s, (B s).det = 1) ∧
      U = fun s => (B s)⁻¹ * manyNodeMatrix K node s := by
  let B := fun s => manyNodeMatrix K node s * (U s)⁻¹
  have hb (s : S) : (B s).det = 1 := by
    unfold B
    rw [det_mul, manyNodeMatrix_det, det_nonsing_inv, hu, inv_one, one_mul]
  refine ⟨B,hb,?_⟩
  funext s
  have h : B s * U s = manyNodeMatrix K node s := by
    unfold B
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (by rw [hu]; exact isUnit_one), Matrix.mul_one]
  calc
    U s = (B s)⁻¹ * (B s * U s) := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (by rw [hb]; exact isUnit_one), Matrix.one_mul]
    _ = _ := by rw [h]

#print axioms finalJetManyReference
end Q484.Signed.Direct
