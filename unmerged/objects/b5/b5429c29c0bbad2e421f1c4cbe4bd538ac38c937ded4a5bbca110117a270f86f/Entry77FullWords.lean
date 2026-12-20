import Q484.Katz.Entry77ExactWords
import Q484.Katz.Entry77LiftReceiving
import Q484.Katz.Entry77PureNorm
namespace Q484.Katz
open Q484.Crystal Q484.JointCrystal Q484.Criterion Q484.HeightGrid MvPolynomial
set_option maxHeartbeats 2000000

theorem entry77FullWords {I J F K X Ξ T S : Type}
    [Fintype (Col I J)] [DecidableEq (Col I J)] [IsEmpty I] [IsEmpty J]
    [Field F] [CharZero F] [NormedField K] [CharZero K] [IsUltrametricDist K]
    {L : S → Type} [∀ v, NormedField (L v)] [∀ v, CharZero (L v)]
    (σ : ∀ v, F →+* L v) (lift : ∀ v, L v →+* K)
    (iso : ∀ v a, ‖lift v a‖ = ‖a‖)
    (D : ∀ v, Matrix (Fin 2) (Fin 2) (L v)) (B : Matrix (Fin 2) (Fin 2) K)
    (h : ∀ v, (D v).map (lift v) = B) (det : B.det = 1)
    (p : MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) ℚ) {n : ℕ} (y : Node I J n)
    (raw : Ξ → Matrix X X F)
    (polyL : S → Ξ → Matrix X X (MvPolynomial (MarkParam (Fin 2) Empty) F))
    (s : Finset T) (c : S → Ξ → X → X → T → F)
    (words : S → Ξ → X → X → T → List (Fin (2 * degreeBound p) → Col I J))
    (localM scale : ℝ)
    (bound : ∀ v z i j t, t ∈ s → ‖σ v (c v z i j t)‖ ≤ (2:ℝ)^localM)
    (hr : ∀ v z i j, raw z i j = entry77Expand s (c v z i j) (words v z i j)
      (Q484.Readout.pureCoordinates _ (jetDirection I J F)))
    (he : ∀ v z i j, polyL v z i j = entry77Expand s (C ∘ c v z i j) (words v z i j)
      (fun w => MvPolynomial.map (algebraMap ℚ F) (entry77FullPoly entry77Idx p
        (fiveShears (fun i => ((y (.inr i)).val : ℚ))) w))) :
    Entry77FiniteWords σ (fun v => entry77Pt (D v)) raw polyL localM scale
      (receivingJet p 0 B 0 0 y = Q484.Readout.pureCoordinates _ (jetDirection I J K)) := by
  refine entry77ExactWords σ lift iso _ raw polyL s c words _ _ _ _ localM scale
    (entry77PureNorm I J K _) bound ?_ (fun v => entry77LiftReceiving (σ v) (lift v) (D v) B (h v) det p y) hr he
  intro v w
  simp only [Q484.Readout.pureCoordinates,map_prod]
  apply Finset.prod_congr rfl
  intro i _
  cases w i <;> simp [jetDirection,Matrix.one_apply] <;> split <;> simp
#print axioms entry77FullWords
end Q484.Katz

