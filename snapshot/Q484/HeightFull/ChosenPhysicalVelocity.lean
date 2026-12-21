import Q484.HeightFull.ChosenPhysicalShear
import Q484.HeightFull.ChosenActualTangent
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal Matrix
noncomputable section
variable {I J F K : Type} [Field F] [NormedField K] [CharZero K]
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)] {d : ℕ}
theorem chosenPhysicalVelocity (row col : J → I) (z : MarkParam I J → K)
    (σ : F →+* K) (n : ℕ) (e : Fin d ≃ Col I J) :
    let u := fun j s => shearMatrix row col z s (e j)
    let t := fun j => chosenPhysicalTangent (σ (n:F)) (Pi.single (e j) 1)
    (∀ i j a, chosenStartVelocity σ n u i j a + chosenShiftVelocity σ n u z i j a =
      t j (.log i a)) ∧
    (∀ b j, -σ (n:F) * u j (.center b) + σ (n:F) * u j .scalar * z (.inl (.inr b)) =
      t j (.center b) - z (.inr (col b)) * t j (.log (row b) 0) +
        z (.inl (.inl (col b,0))) * t j (.log (row b) 1)) := by
  intro u t
  have h (j : Fin d) := chosenPhysicalShear row col z (σ (n:F)) (Pi.single (e j) 1)
  have he (j : Fin d) : shearMatrix row col z *ᵥ Pi.single (e j) 1 = u j := by
    simp [Matrix.mulVec_single,u]
    rfl
  simp only [he] at h
  constructor
  · intro i j a
    unfold chosenStartVelocity chosenShiftVelocity
    rw [(h j).2.1 i a,(h j).1]
    unfold t
    ring
  · intro b j
    rw [(h j).2.2.2 b,(h j).1]
    unfold t
    ring
#print axioms chosenPhysicalVelocity
end
end Q484.Signed.Direct
