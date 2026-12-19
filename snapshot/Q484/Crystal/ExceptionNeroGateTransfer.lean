import Q484.Crystal.ExceptionNeroGateMate
import Q484.Crystal.Unipotent

namespace Q484.Crystal
open MvPolynomial
noncomputable section
variable {I L K : Type} [Field L] [Field K]

private def gateSub (t : I × Fin 2 × Fin 2) : MvPolynomial (I × Fin 5) L :=
  let z := fun j : Fin 5 => (X (t.1,j) : MvPolynomial (I × Fin 5) L)
  (!![1,z 0;0,1] * !![1,0;z 1,1] * !![1,z 2;0,1] *
    !![1,0;z 3,1] * !![1,z 4;0,1]) t.2.1 t.2.2

private theorem gateSub_eval (τ : L →+* K) (x : I × Fin 5 → K)
    (P : MvPolynomial (I × Fin 2 × Fin 2) L) :
    eval₂Hom τ x (aeval (gateSub (L := L)) P) =
      eval₂Hom τ (fun t : I × Fin 2 × Fin 2 =>
        fiveShears (fun j => x (t.1,j)) t.2.1 t.2.2) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p t hp =>
    rw [map_mul,map_mul,hp,map_mul,aeval_X,eval₂Hom_X']
    apply congrArg (_ * ·)
    rcases t with ⟨i,a,b⟩
    fin_cases a <;> fin_cases b <;>
      simp [gateSub,fiveShears,upperShear,lowerShear,Matrix.mul_apply,
        Fin.sum_univ_two]

theorem exceptionNeroGateTransfer [Infinite L] (τ : L →+* K)
    (P Q : MvPolynomial (I × Fin 2 × Fin 2) L)
    (h : ∀ g : I → NeroSL L,
      eval (fun t : I × Fin 2 × Fin 2 => (g t.1).val t.2.1 t.2.2) P =
      eval (fun t : I × Fin 2 × Fin 2 => (g t.1).val t.2.1 t.2.2) Q)
    (G : I → NeroSL K) :
    eval₂Hom τ (fun t : I × Fin 2 × Fin 2 => (G t.1).val t.2.1 t.2.2) P =
    eval₂Hom τ (fun t : I × Fin 2 × Fin 2 => (G t.1).val t.2.1 t.2.2) Q := by
  classical
  have eq : aeval (gateSub (L := L)) P = aeval (gateSub (L := L)) Q := by
    apply MvPolynomial.funext
    intro x
    change eval₂Hom (RingHom.id L) x (aeval (gateSub (L := L)) P) =
      eval₂Hom (RingHom.id L) x (aeval (gateSub (L := L)) Q)
    rw [gateSub_eval,gateSub_eval]
    exact h (fun i => ⟨fiveShears (fun j => x (i,j)), fiveShears_det _⟩)
  choose z hz using fun i => fiveShears_surj (G i).val (G i).property
  have res := congrArg (eval₂Hom τ (fun t : I × Fin 5 => z t.1 t.2)) eq
  rw [gateSub_eval,gateSub_eval] at res
  simpa only [hz] using res

#print axioms exceptionNeroGateTransfer
end
end Q484.Crystal
