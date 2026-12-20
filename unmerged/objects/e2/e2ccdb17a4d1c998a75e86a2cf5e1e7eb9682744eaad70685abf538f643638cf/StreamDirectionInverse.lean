import Q484.SingleCrystal.StreamDirectionBox
import Q484.JointCrystal.ManyMatrixBound
namespace Q484.CompareFull
open Q484.JointCrystal Q484.CrystalFull Q484.Crystal Matrix
variable {S : Type} [Fintype S] [DecidableEq S] {d : ℕ}
    (h : Fin d ≃ Letter S) (A : Frame ℂ)

theorem streamDirectionInverse (T : S → Frame ℂ) (ha : A.det ≠ 0)
    (ht : ∀ s, (T s).det = 1) (R : ℝ) (hr : 0 ≤ R)
    (hb : ∀ (s : Option S) (i j : Fin 2), ‖(s.elim A (fun u => A * T u)) i j‖ ≤ R) :
    ∃ Z : Matrix (Fin d) (Fin d) ℂ,
      Z * manyBoxBasis h A (fun u => A * T u) = 1 ∧
      (∀ i j, ‖manyBoxBasis h A (fun u => A * T u) i j‖ ≤ R) ∧
      (∀ i j, ‖Z i j‖ ≤ ‖A.det⁻¹‖ * R) := by
  let U := fun s : Option S => s.elim A (fun u => A * T u)
  have hd (s : Option S) : (U s).det = A.det := by
    cases s <;> simp [U,Matrix.det_mul,ht]
  have hmul : leftFamily U * leftFamily (fun s => (U s)⁻¹) = 1 := by
    rw [← leftFamily_mul]
    have e : (fun s => U s * (U s)⁻¹) = (fun _ : Option S => (1 : Frame ℂ)) := by
      funext s
      exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ((hd s).symm ▸ ha))
    rw [e,leftFamily_one]
  have hi (s : Option S) (i j : Fin 2) : ‖(U s)⁻¹ i j‖ ≤ ‖A.det⁻¹‖ * R := by
    rw [Matrix.inv_def,Ring.inverse_eq_inv,hd,Matrix.smul_apply,smul_eq_mul,norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two] <;> exact hb s _ _
  refine ⟨((leftFamily (fun s => (U s)⁻¹)).submatrix h h)ᵀ,?_,?_,?_⟩
  · change _ * ((leftFamily U).submatrix h h)ᵀ = 1
    rw [← Matrix.transpose_mul,Matrix.submatrix_mul_equiv,hmul,Matrix.submatrix_one_equiv,Matrix.transpose_one]
  · intro i j
    change ‖leftFamily U (h j) (h i)‖ ≤ R
    simp only [leftFamily,Matrix.of_apply]
    split
    · exact hb _ _ _
    · simpa using hr
  · intro i j
    change ‖leftFamily (fun s => (U s)⁻¹) (h j) (h i)‖ ≤ _
    simp only [leftFamily,Matrix.of_apply]
    split
    · exact hi _ _ _
    · rw [norm_zero]; exact mul_nonneg (norm_nonneg _) hr

#print axioms streamDirectionInverse
end Q484.CompareFull
