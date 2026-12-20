import Q484.HeightFull.ChosenTransportMatrix
import Q484.Smooth.SimplexMass
namespace Q484.HeightGrid
open Q484.Signed.Direct Q484.Crystal Q484.Smooth Matrix MvPolynomial
open scoped Classical
variable {I J F : Type} [Field F] [DecidableEq (Col I J)]
  (row col : J → I)

set_option maxHeartbeats 2000000 in
theorem chosenTransportEntry (i j : Col I J) :
    let p := chosenTransportMatrix row col F i j
    p = 0 ∨ p = 1 ∨ ∃ a, p = X a ∨ p = -X a := by
  dsimp only
  cases j with
  | log t a =>
    fin_cases a <;> cases i <;>
      simp [chosenTransportMatrix,transportedJet,Pi.single_apply] <;>
      (try split_ifs) <;> (try simp) <;> first | exact Or.inr (Or.inr ⟨_, Or.inl rfl⟩) | exact Or.inr (Or.inr ⟨_, Or.inr rfl⟩) | exact ⟨_,Or.inl rfl⟩ | exact ⟨_,Or.inr rfl⟩ | aesop
  | _ =>
    cases i <;> simp [chosenTransportMatrix,transportedJet,Pi.single_apply] <;>
      (try split_ifs) <;> (try simp) <;> first | exact Or.inr (Or.inr ⟨_, Or.inl rfl⟩) | exact Or.inr (Or.inr ⟨_, Or.inr rfl⟩) | exact ⟨_,Or.inl rfl⟩ | exact ⟨_,Or.inr rfl⟩ | aesop

theorem chosenTransportDegree (i j : Col I J) :
    (chosenTransportMatrix row col F i j).totalDegree ≤ 1 := by
  rcases chosenTransportEntry (F := F) row col i j with h|h|⟨a,h|h⟩ <;> rw [h] <;> simp

theorem chosenTransportMass (φ : F →+* ℂ) (i j : Col I J) :
    simplexMass (MvPolynomial.map φ (chosenTransportMatrix row col F i j)) ≤ 1 := by
  rcases chosenTransportEntry (F := F) row col i j with h|h|⟨a,h|h⟩ <;> rw [h]
  · simp [simplexMass]
  · rw [map_one]; exact simplexMass_one
  · rw [MvPolynomial.map_X]; exact simplexMass_X _
  · rw [map_neg,MvPolynomial.map_X,← zero_sub]
    refine (simplexMass_sub _ _).trans ?_
    simpa [simplexMass] using simplexMass_X a

#print axioms chosenTransportEntry
#print axioms chosenTransportDegree
#print axioms chosenTransportMass
end Q484.HeightGrid
