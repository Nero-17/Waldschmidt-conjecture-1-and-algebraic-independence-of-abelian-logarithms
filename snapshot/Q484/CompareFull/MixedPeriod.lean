import Q484.Readout.JetSample

namespace Q484.CompareFull
open Matrix Q484.Main Q484.Readout
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {d : ℕ}

def mixedPeriod (index : Fin d ≃ Letter I) (ω : ℂ) (U : Matrix I I ℂ) (v : I → ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ((periodDiagonal ω U * jetMatrix v).submatrix index index)ᵀ

theorem mixedPeriod_leftInverse (index : Fin d ≃ Letter I) (ω : ℂ)
    (U : Matrix I I ℂ) (v : I → ℂ) (hω : ω ≠ 0) (hU : IsUnit U.det) :
    ∃ W : Matrix (Fin d) (Fin d) ℂ, W * mixedPeriod index ω U v = 1 := by
  have hd : periodDiagonal ω U * periodDiagonal ω⁻¹ U⁻¹ = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    obtain ⟨⟨x, y, S⟩, he⟩ := (blockColumns (ι := I) (K := ℂ)).surjective (Pi.single i 1)
    rw [← he, ← Matrix.mulVec_mulVec, periodDiagonal_apply, periodDiagonal_apply]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv U hU, Matrix.one_mulVec,
      mul_inv_cancel_left₀ hω]
  have hj : IsUnit (jetMatrix v).det := by rw [jetMatrix_det]; exact isUnit_one
  let A := periodDiagonal ω U * jetMatrix v
  let B := (jetMatrix v)⁻¹ * periodDiagonal ω⁻¹ U⁻¹
  have hab : A * B = 1 := by
    unfold A B
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (jetMatrix v), Matrix.mul_nonsing_inv _ hj,
      Matrix.one_mul, hd]
  refine ⟨(B.submatrix index index)ᵀ, ?_⟩
  change (B.submatrix index index)ᵀ * (A.submatrix index index)ᵀ = 1
  rw [← Matrix.transpose_mul]
  have h : A.submatrix index index * B.submatrix index index = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    change (∑ k : Fin d, A (index i) (index k) * B (index k) (index j)) = _
    rw [index.sum_comp (fun k => A (index i) k * B k (index j))]
    change (A * B) (index i) (index j) = _
    simp only [hab, Matrix.one_apply, index.injective.eq_iff]
  rw [h, Matrix.transpose_one]

theorem mixedPeriod_image (index : Fin d ≃ Letter I) (ω : ℂ)
    (U : Matrix I I ℂ) (v : I → ℂ) :
    (mixedPeriod index ω U v)ᵀ *ᵥ (jetDirection I ℂ ∘ index) =
      periodVector ω U v ∘ index := by
  rw [mixedPeriod, Matrix.transpose_transpose, ← jetDirection_image, Matrix.mulVec_mulVec]
  funext i
  exact index.sum_comp (fun k => (periodDiagonal ω U * jetMatrix v) (index i) k *
    jetDirection I ℂ k)

end
end Q484.CompareFull
