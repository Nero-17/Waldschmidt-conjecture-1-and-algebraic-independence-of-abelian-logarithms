import Q484.JointCrystal.ManyDirectionReindex
import Q484.Smooth.GlobalCosetDirection
namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull Q484.Readout Q484.Smooth Matrix
noncomputable section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {d : ℕ}
    (h : Fin d ≃ Letter σ) (A : Frame ℂ) (U : σ → Frame ℂ)

def manyBoxBasis : Matrix (Fin d) (Fin d) ℂ :=
  ((leftFamily (fun i : Option σ => i.elim A U)).submatrix h h)ᵀ

theorem manyBoxBasis_unit (hA : A.det ≠ 0) (hU : ∀ s, (U s).det ≠ 0) :
    IsUnit (manyBoxBasis h A U).det := by
  let B (i : Option σ × Fin 2) : Frame ℂ := i.1.elim A U
  have e : leftFamily (fun i : Option σ => i.elim A U) =
      (Matrix.blockDiagonal B).submatrix (manyBlockIndex σ) (manyBlockIndex σ) := by
    ext ⟨i,j,k⟩ ⟨l,m,n⟩
    simp [leftFamily,Matrix.blockDiagonal_apply,manyBlockIndex,B]
  rw [manyBoxBasis, det_transpose, Matrix.det_submatrix_equiv_self h, e,
    Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal, isUnit_iff_ne_zero]
  apply Finset.prod_ne_zero_iff.mpr
  rintro ⟨_|i,j⟩ _
  · exact hA
  · exact hU i

theorem manyBoxBasis_direction :
    (manyBoxBasis h A U)ᵀ *ᵥ (manyDirection σ ℂ ∘ h) = pairEntry A U ∘ h := by
  rw [manyBoxBasis, transpose_transpose, manyReindexMulVec]
  funext i
  simp only [Function.comp_apply,manyLeft_apply]
  exact congrArg (fun M : Frame ℂ => M (h i).2.1 (h i).2.2)
    (Matrix.mul_one ((h i).1.elim A U))

theorem manyBoxSample {k : ℕ} (g : Fin (2*k) → Fin d) :
    globalFullTransform (fun _ : Fin (2*k) => manyBoxBasis h A U)
      (pureCoordinates (2*k) (manyDirection σ ℂ ∘ h)) g =
    pairColumn k A U (Equiv.arrowCongr (Equiv.refl (Fin (2*k))) h g) := by
  have eq := globalFullTransform_pure (fun _ : Fin (2*k) => manyBoxBasis h A U)
    (fun _ => manyDirection σ ℂ ∘ h) g
  simp only [manyBoxBasis_direction] at eq
  exact eq

#print axioms manyBoxSample
#print axioms manyBoxBasis_unit
end
end Q484.JointCrystal
