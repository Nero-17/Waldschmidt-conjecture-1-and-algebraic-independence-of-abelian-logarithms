import Q484.Katz.Entry77FullPoly
import Q484.HeightGrid.Shear
namespace Q484.Katz
open Q484.Crystal Q484.JointCrystal Q484.Criterion Q484.HeightGrid MvPolynomial
noncomputable section
variable {I J K : Type} [Fintype (Col I J)] [DecidableEq (Col I J)]
  [Field K] [CharZero K]
set_option maxHeartbeats 2000000

def entry77Idx (ij : Fin 2 × Fin 2) : MarkParam (Fin 2) Empty := .inl (.inl ij)

def entry77Pt (B : Matrix (Fin 2) (Fin 2) K) : MarkParam (Fin 2) Empty → K
  | .inl (.inl ij) => B ij.1 ij.2
  | _ => 0

theorem entry77Idx_injective : Function.Injective entry77Idx := by
  intro x y h
  exact Sum.inl.inj (Sum.inl.inj h)

theorem entry77Param_card : Fintype.card (MarkParam (Fin 2) Empty) = 6 := by
  simp [MarkParam,MarkIndex]

variable [IsEmpty I] [IsEmpty J]

theorem entry77MarkParam (B : Matrix (Fin 2) (Fin 2) K) (det : B.det = 1)
    (p : MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) ℚ)
    (A : Matrix (Fin 2) (Fin 2) ℚ) (k : ℕ) :
    (fun w : Fin k → Col I J => aeval (entry77Pt B) (entry77FullPoly entry77Idx p A w)) =
      polyH k (Q484.Readout.pureCoordinates k) (jetMatrix B 0 0)
        (jetMatrix (A.map (algebraMap ℚ K)) 0 0) (jetDirection I J K)
        (aeval (markedEntries 0 B) p) (aeval (markedEntries 0 (A.map (algebraMap ℚ K))) p) :=
  entry77FullPoly_eval entry77Idx (entry77Pt B) B (fun _ _ => rfl) det p A k

theorem entry77MarkParam_zero (B : Matrix (Fin 2) (Fin 2) K) (det : B.det = 1)
    (p : MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) ℚ)
    (hp : aeval (markedEntries 0 B) p = 0)
    (A : Matrix (Fin 2) (Fin 2) ℚ) (k : ℕ) :
    (fun w : Fin k → Col I J => aeval (entry77Pt B) (entry77FullPoly entry77Idx p A w)) =
      Q484.Readout.pureCoordinates k (jetDirection I J K) := by
  rw [entry77MarkParam B det p A k]
  exact polyH_true _ _ _ _ _ _ _ (jetMatrix_det B _ _ det) hp

#print axioms entry77MarkParam_zero
end
end Q484.Katz
