import Q484.Katz.Entry77MarkParam
import Q484.Katz.Entry77FullReceiving

namespace Q484.Katz
open Q484.Crystal Q484.JointCrystal Q484.Criterion Q484.HeightGrid MvPolynomial
variable {I J F D K : Type} [Fintype (Col I J)] [DecidableEq (Col I J)] [IsEmpty I] [IsEmpty J]
  [Field F] [CharZero F] [Field D] [CharZero D] [Field K] [CharZero K]
set_option maxHeartbeats 2000000

theorem entry77LiftEval {V : Type} (σ : F →+* D) (lift : D →+* K) (x : V → D)
    (q : MvPolynomial V ℚ) :
    lift (eval x (MvPolynomial.map σ (MvPolynomial.map (algebraMap ℚ F) q))) =
      aeval (lift ∘ x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | mul_X a i ha => simp only [map_mul,map_X,eval_X,aeval_X,ha,Function.comp_apply]

theorem entry77LiftReceiving (σ : F →+* D) (lift : D →+* K)
    (T : Matrix (Fin 2) (Fin 2) D) (B : Matrix (Fin 2) (Fin 2) K)
    (h : T.map lift = B) (det : B.det = 1)
    (p : MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) ℚ)
    {n : ℕ} (y : Node I J n) (w : Fin (2 * degreeBound p) → Col I J) :
    lift (eval (entry77Pt T) (MvPolynomial.map σ (MvPolynomial.map (algebraMap ℚ F)
      (entry77FullPoly entry77Idx p (fiveShears (fun i => ((y (.inr i)).val : ℚ))) w)))) =
        receivingJet p 0 B 0 0 y w := by
  rw [entry77LiftEval]
  have he (i j : Fin 2) : (lift ∘ entry77Pt T) (entry77Idx (i,j)) = B i j := by
    rw [← h]
    rfl
  exact congrFun (entry77FullReceiving entry77Idx (lift ∘ entry77Pt T) B he det p y) w

#print axioms entry77LiftReceiving
end Q484.Katz
