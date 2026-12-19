import Q484.HeightFull.ChosenPhysicalShear
import Q484.SignedFull.DirectFinalJetMarkedAffine
namespace Q484.Signed.Direct
open Q484.JointCrystal Q484.HeightGrid Q484.Crystal Matrix MvPolynomial
noncomputable section
variable {I J F K : Type} [Field F] [Field K] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
def chosenColumnFactor (n : K) : Col I J → K
  | .log _ _ | .center _ => -n
  | _ => 1

theorem chosenPhysicalSingle (n : K) (j : Col I J) :
    chosenPhysicalTangent n (Pi.single j 1) = chosenColumnFactor n j • Pi.single j 1 := by
  funext i
  by_cases h : i = j
  · subst i
    cases j <;> simp [chosenPhysicalTangent,chosenColumnFactor]
  · cases i <;> simp [chosenPhysicalTangent,Pi.single_eq_of_ne h]

theorem chosenPhysicalTransport (row col : J → I) (z : MarkParam I J → K) (n : ℕ) (j : Col I J) :
    chosenPhysicalTangent (n:K) (shearMatrix row col z *ᵥ Pi.single j 1) =
    chosenColumnFactor (n:K) j • transportedJet (fun _ : Unit => 1) (fun _ => ()) n
      (fun i a => z (.inl (.inl (i,a)))) (fun b => z (.inl (.inr b))) row col
      (fun i => z (.inr i)) (fun i => z (.inl (.inl (i,0)))) (Pi.single j 1) () := by
  have h := chosenPhysicalShear row col z (n:K) (Pi.single j 1)
  dsimp only at h
  rw [chosenPhysicalSingle] at h
  funext i
  cases i with
  | scalar => exact h.1
  | log i a =>
    have he := h.2.1 i a
    simp only [chosenPhysicalTangent,chosenFactor,chosenAxis,Sum.elim_inl,Pi.smul_apply,
      smul_eq_mul,transportedJet,one_mulVec] at he ⊢
    rw [he]
    ring
  | center b =>
    have he := h.2.2.2 b
    simp only [chosenPhysicalTangent,Pi.smul_apply,smul_eq_mul,transportedJet] at he ⊢
    rw [he]
    ring
  | moving a b => simpa [chosenFactor,chosenAxis,chosenPhysicalTangent,transportedJet] using h.2.2.1 (.inl b) a
  | fixed a b => simpa [chosenFactor,chosenAxis,chosenPhysicalTangent,transportedJet] using h.2.2.1 (.inr b) a

theorem chosenPhysicalMarked (row col : J → I) (z : MarkParam I J → K) (n : ℕ)
    (σ : F →+* K) (s : I → F)
    (hs : ∀ i, z (.inl (.inl (i,1))) = z (.inr i) - (σ (s i))⁻¹) (i j : Col I J) :
    chosenPhysicalTangent (n:K) (fun i => shearMatrix row col z i j) i =
    chosenColumnFactor (n:K) j * eval₂Hom σ (manyEntries (projectMarks z) (fun _ : Unit => 1))
      (finalJetMatrix F (fun _ => ()) () n row col (finalJetMarkedChi s) (finalJetMarkedQ F) i j) := by
  have h := congrFun (chosenPhysicalTransport row col z n j) i
  rw [finalJetMarked_entry s σ (projectMarks z) (fun _ : Unit => 1) (fun _ => ()) () n row col
    (fun i => z (.inr i)) (fun i => z (.inl (.inl (i,0)))) hs (fun _ => rfl)]
  simp only [Matrix.mulVec_single,MulOpposite.op_one,one_smul] at h
  exact h

#print axioms chosenPhysicalTransport
#print axioms chosenPhysicalMarked
end
end Q484.Signed.Direct
