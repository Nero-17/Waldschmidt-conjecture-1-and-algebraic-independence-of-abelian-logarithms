import Q484.HeightComplex.ChartScaled
import Q484.HeightFull.ChosenGeneratorField

namespace Q484.Signed.Direct
open Q484.Height.MarkedProjection Q484.HeightGrid MvPolynomial
noncomputable section

abbrev PsiAxis (I : Type) := I ⊕ (Fin 2 ⊕ Fin 2)
abbrev PsiGenerator (I J : Type) := ChosenGenerator I J ⊕ J

variable {I J : Type} {K : PsiAxis I → Type} (e : Sigma K ≃ J)

def psiChartVar : Unit × P K → Option (PsiGenerator I J)
  | (_, none) => none
  | (_, some (.inl _)) => some (.inl (.inl ()))
  | (_, some (.inr (.inl ir))) => some (.inl (.inr (.inl ir)))
  | (_, some (.inr (.inr (j,r)))) =>
    some (![.inr (e j), .inl (.inr (.inr (e j,false))), .inl (.inr (.inr (e j,true)))] r)

def psiChartValues (v : Values (F := ℂ) K) : PsiGenerator I J → ℂ
  | .inl (.inl _) => v.X
  | .inl (.inr (.inl (i,r))) => ![v.B i,v.W i,v.W' i] r
  | .inl (.inr (.inr (j,b))) =>
    if b then (v.Y (e.symm j).1 (e.symm j).2)⁻¹ else v.Y (e.symm j).1 (e.symm j).2
  | .inr j => (v.W (e.symm j).1 - v.U (e.symm j).1 (e.symm j).2)⁻¹

theorem psiChartVar_eval (v : Values (F := ℂ) K) (j : Unit × P K) :
    (psiChartVar e j).elim 1 (psiChartValues e v) = affine v j := by
  rcases j with ⟨_, _ | (_ | (ir | ⟨⟨i,j⟩,r⟩))⟩
  · rfl
  · rfl
  · rcases ir with ⟨i,r⟩; rfl
  · have h (f : Sigma K → ℂ) : f (e.symm (e ⟨i,j⟩)) = f ⟨i,j⟩ :=
      congrArg f (e.symm_apply_apply _)
    fin_cases r <;> simp [psiChartVar,psiChartValues,affine,coord]
    all_goals first
      | exact h (fun s => v.U s.1 s.2)
      | exact h (fun s => v.Y s.1 s.2)
      | exact h (fun s => v.W s.1 - v.U s.1 s.2)

variable {F : Type} [Field F]

def psiChartPoly (p : MvPolynomial (Unit × P K) F) : MvPolynomial (PsiGenerator I J) F :=
  aeval (fun j => (psiChartVar e j).elim 1 X) p

theorem psiChartPoly_eval (φ : F →+* ℂ) (v : Values (F := ℂ) K)
    (p : MvPolynomial (Unit × P K) F) :
    eval (psiChartValues e v) (MvPolynomial.map φ (psiChartPoly e p)) =
      eval (affine v) (MvPolynomial.map φ p) := by
  unfold psiChartPoly
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq,map_add,map_add]
  | mul_X p j hp =>
    rw [map_mul,aeval_X,map_mul,map_mul,hp,map_mul,map_X,map_mul,eval_X,← psiChartVar_eval e v j]
    cases psiChartVar e j <;> simp

#print axioms psiChartPoly_eval
end
end Q484.Signed.Direct
