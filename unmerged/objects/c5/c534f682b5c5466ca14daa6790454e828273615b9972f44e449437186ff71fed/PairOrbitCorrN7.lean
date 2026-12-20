import Mathlib
namespace Q484.JointCrystal
theorem pairOrbitCorrN7 {X K F : Type}
    [Fintype X] [Field K] [Field F] [Algebra K F]
    (g : F ≃ₐ[K] F) (p : Equiv.Perm X)
    (raw corr : Matrix X X F)
    (hr : raw.map g = raw.submatrix p p)
    (hc : corr.map g = corr.submatrix p p) :
    (raw * corr).map g = (raw * corr).submatrix p p := by
  ext a b
  simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.mul_apply, map_sum, map_mul]
  refine Fintype.sum_equiv p _ _ ?_
  intro i
  have h₁ : g (raw a i) = raw (p a) (p i) := congrArg (fun M : Matrix X X F => M a i) hr
  have h₂ : g (corr i b) = corr (p i) (p b) := congrArg (fun M : Matrix X X F => M i b) hc
  rw [h₁, h₂]

theorem pairOrbitMaskN7 {X K F : Type}
    [Fintype X] [DecidableEq X] [Field K] [Field F] [Algebra K F]
    (g : F ≃ₐ[K] F) (p : Equiv.Perm X)
    (raw : Matrix X X F)
    (hr : raw.map g = raw.submatrix p p)
    (bad : Finset X)
    (stable : ∀ i, p i ∈ bad ↔ i ∈ bad) :
    let corr := Matrix.diagonal (fun i : X => if i ∈ bad then (0 : F) else 1)
    (raw * corr).map g = (raw * corr).submatrix p p := by
  intro corr
  apply pairOrbitCorrN7 g p raw corr hr
  ext a b
  by_cases h : a = b
  · subst b
    simp [corr, stable]
  · have hp : p a ≠ p b := fun e => h (p.injective e)
    simp [corr, Matrix.diagonal_apply, h, hp]
#print axioms pairOrbitMaskN7
end Q484.JointCrystal
