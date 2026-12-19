import Q484.Katz.Entry77FullPoly
namespace Q484.Katz
open Q484.Crystal Q484.JointCrystal Q484.Criterion MvPolynomial Matrix
variable {I J K V : Type} [Fintype (Col I J)] [DecidableEq (Col I J)]
  [Field K] [CharZero K] [IsEmpty I] [IsEmpty J]
set_option maxHeartbeats 1800000

theorem entry77FullReceiving (idx : Fin 2 × Fin 2 → V)
    (pt : V → K) (B : Matrix (Fin 2) (Fin 2) K) (hb : ∀ i j, pt (idx (i,j)) = B i j)
    (det : B.det = 1) (p : MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) ℚ)
    {n : ℕ} (y : Node I J n) :
    (fun w => aeval pt (entry77FullPoly idx p
      (fiveShears (fun i => ((y (.inr i)).val : ℚ))) (k := 2 * degreeBound p) w)) =
      receivingJet p 0 B 0 0 y := by
  rw [entry77FullPoly_eval idx pt B hb det]
  have ha : (fiveShears (fun i => ((y (.inr i)).val : ℚ))).map (algebraMap ℚ K) =
      fiveShears (fun i => ((y (.inr i)).val : K)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [fiveShears, upperShear, lowerShear, Matrix.mul_apply, Fin.sum_univ_two]
  have hz : (fun i : MarkIndex I J => ((y (.inl i)).val : K)) = 0 := Subsingleton.elim _ _
  unfold receivingJet
  dsimp only
  rw [ha, hz]
#print axioms entry77FullReceiving
end Q484.Katz

