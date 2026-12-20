import Q484.MixedFull.CorrectedFrequency
import Q484.Local.ReindexCorrection
import Q484.Local.ReindexedRates

namespace Q484.Mixed
open Q484.Local
open scoped NumberField Classical
set_option maxHeartbeats 1500000

theorem projectedLeft {F X Y R W : Type} [Field F] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (e : X ≃ Y) (Z : R × W → Matrix Y Y F) (proj : Matrix Y Y F)
    (σ : F →+* ℂ) (ideal : R → W → Matrix X X ℂ)
    (bad : ℕ) (ε : ℝ)
    (h : ∀ r w, ∃ L E : Matrix X X ℂ, ((Z (r,w)).submatrix e e).map σ = ideal r w + L + E ∧
      L.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ ε) :
    let left := fun r w => (Z (r,w) * proj).submatrix e e
    (∀ r w, left r w = (Z (r,w)).submatrix e e * proj.submatrix e e) ∧
    (∀ r w, ∃ L E : Matrix X X ℂ, (left r w).map σ = ideal r w + L + E ∧
      L.rank ≤ bad + (1-proj).rank ∧ ∀ i j, ‖E i j‖ ≤ ε) := by
  intro left
  have he (r : R) (w : W) : left r w = (Z (r,w)).submatrix e e * proj.submatrix e e :=
    by simp only [left, Matrix.submatrix_mul_equiv]
  refine ⟨he,fun r w => ?_⟩
  rw [he]
  have hr : (1 - proj.submatrix e e).rank = (1 - proj).rank := by
    have h : 1 - proj.submatrix e e = (1 - proj).submatrix e e := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq]
    rw [h, Matrix.rank_submatrix]
  rw [← hr]
  exact corrected_frequency σ _ _ _ bad ε (h r w)

#print axioms projectedLeft
end Q484.Mixed

