import Q484.JointCrystal.ManyBoxBasis

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull

theorem manyPairInverse {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (h : Fin d ≃ Letter ι) (A : Frame ℂ) (U : ι → Frame ℂ)
    (hA : A.det ≠ 0) (hU : ∀ i, (U i).det ≠ 0) (m : ℕ) :
    ∃ (B₀ : ℝ) (inv : Fin (2*m) → Matrix (Fin d) (Fin d) ℂ), 1 ≤ B₀ ∧
      (∀ i, inv i * manyBoxBasis h A U = 1) ∧
      (∀ i j, ‖manyBoxBasis h A U i j‖ ≤ B₀) ∧ (∀ t i j, ‖inv t i j‖ ≤ B₀) := by
  let B := manyBoxBasis h A U
  obtain ⟨b,hb⟩ := (Set.finite_range (fun p : Fin d × Fin d =>
    max ‖B p.1 p.2‖ ‖B⁻¹ p.1 p.2‖)).bddAbove
  have bound (i j : Fin d) : max ‖B i j‖ ‖B⁻¹ i j‖ ≤ max 1 b :=
    le_trans (hb ⟨(i,j),rfl⟩) (le_max_right _ _)
  exact ⟨max 1 b, fun _ => B⁻¹, le_max_left _ _,
    fun _ => Matrix.nonsing_inv_mul B (manyBoxBasis_unit h A U hA hU),
    fun i j => (le_max_left _ _).trans (bound i j),
    fun _ i j => (le_max_right _ _).trans (bound i j)⟩

#print axioms manyPairInverse
end Q484.JointCrystal
