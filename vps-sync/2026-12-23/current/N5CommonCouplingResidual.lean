import Mathlib
namespace Q484.Sampling
open Matrix

theorem n5CommonCouplingResidual {I J Occ Direction : Type}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (left : Matrix I J ℂ) (right : Matrix J I ℂ)
    (ideal : Bool → Direction → Matrix J J ℂ)
    (actual : Bool → Occ → Matrix I I ℂ)
    (original perturbed : Direction) (bound : ℝ)
    (cost : ∀ s o, ((actual s o - left * ideal s original * right).rank : ℝ) ≤
      bound * Fintype.card I) :
    ∃ corrected : Bool → Occ → Matrix I I ℂ, ∀ s o,
      corrected s o = actual s o + left * (ideal s perturbed - ideal s original) * right ∧
      corrected s o = actual s o + left * ideal s perturbed * right -
        left * ideal s original * right ∧
      corrected s o - left * ideal s perturbed * right =
        actual s o - left * ideal s original * right ∧
      (corrected s o - left * ideal s perturbed * right).rank =
        (actual s o - left * ideal s original * right).rank ∧
      ((corrected s o - left * ideal s perturbed * right).rank : ℝ) ≤
        bound * Fintype.card I := by
  refine ⟨fun s o => actual s o + left * (ideal s perturbed - ideal s original) * right,?_⟩
  intro s o
  refine ⟨rfl,?_,?_⟩
  · dsimp only
    rw [Matrix.mul_sub,Matrix.sub_mul,add_sub_assoc]
  · have he : actual s o + left * (ideal s perturbed - ideal s original) * right -
        left * ideal s perturbed * right = actual s o - left * ideal s original * right := by
      rw [Matrix.mul_sub,Matrix.sub_mul]
      abel
    exact ⟨he,congrArg Matrix.rank he,by rw [he]; exact cost s o⟩
#print axioms n5CommonCouplingResidual
end Q484.Sampling
