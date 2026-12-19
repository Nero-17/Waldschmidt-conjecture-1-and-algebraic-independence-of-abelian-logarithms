import Q484.HeightFull.ChosenGeneratorField
import Q484.HeightGrid.Shear
namespace Q484.HeightGrid
open Q484.Crystal Matrix
noncomputable section
variable {I J K : Type} [Field K] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
def chosenPhysicalTangent (n : K) (ξ : Col I J → K) : Col I J → K
  | .log i a => -n * ξ (.log i a)
  | .center j => -n * ξ (.center j)
  | s => ξ s

theorem chosenPhysicalShear (row col : J → I) (z : MarkParam I J → K) (n : K) (ξ : Col I J → K) :
    let t := chosenPhysicalTangent n ξ
    let u := shearMatrix row col z *ᵥ ξ
    u .scalar = t .scalar ∧
    (∀ i a, chosenFactor (I:=I) n (.inl i) * u (chosenAxis (.inl i) a) =
      t (.log i a) - n * z (.inl (.inl (i,a))) * t .scalar) ∧
    (∀ i a, chosenFactor (I:=I) n (.inr i) * u (chosenAxis (.inr i) a) =
      t (chosenAxis (.inr i) a)) ∧
    (∀ j, -n * u (.center j) =
      t (.center j) - z (.inr (col j)) * t (.log (row j) 0) +
      z (.inl (.inl (col j,0))) * t (.log (row j) 1) - n * z (.inl (.inr j)) * t .scalar) := by
  rw [shearMatrix,LinearMap.toMatrix'_mulVec]
  intro t u
  have hu (i : Col I J) : u i = cross row col z Finset.univ ξ i + shift z i * ξ .scalar := rfl
  refine ⟨?_,?_,?_,?_⟩
  · simp [hu,cross,shift,t,chosenPhysicalTangent]
  · intro i a
    simp [hu,cross,shift,t,chosenPhysicalTangent,chosenAxis,chosenFactor]
    ring
  · rintro (i|i) a <;> simp [hu,cross,shift,t,chosenPhysicalTangent,chosenAxis,chosenFactor]
  · intro j
    simp [hu,cross,shift,t,chosenPhysicalTangent]
    ring
#print axioms chosenPhysicalShear
end
end Q484.HeightGrid
