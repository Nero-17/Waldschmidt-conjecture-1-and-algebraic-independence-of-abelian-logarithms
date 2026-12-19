import Q484.Crystal.ExceptionNeroModeModel
import Q484.Crystal.ExceptionNeroConcreteMate

namespace Q484.Crystal

/-- The twisted conjugate of a whole legal row uses the very same labels.
The minus signs belong to the second rows before summing over the modes. -/
theorem exceptionNeroModeMate {L D I H : Type} [Field L] [CharZero L]
    [Fintype D] [DecidableEq D] {N : ℕ} {m : D → ℕ}
    (e : (Σ a, Fin (m a)) ≃ Fin N) (tag : ∀ a, Fin (m a) → Fin 4)
    (port : D → I) (bar : L ≃+* L) (hb : ∀ x, bar (bar x) = x)
    (w : L) (hw : w^2 = -3) (hbar : bar w = -w)
    (G : H → I → Matrix (Fin 2) (Fin 2) L) (r : Fin N → Fin 2)
    (v : (∀ a, NeroBalanced (m a)) → L) (h : H) :
    let p := neroConcreteNormalize (neroConcreteP w)
    let q := neroConcreteNormalize (neroConcreteQ w)
    bar (neroModeTest e p q tag port
      (fun x i => (!![0,1;-1,0] : Matrix (Fin 2) (Fin 2) L) * (G x i).map bar) r v h) =
      neroModeTest e q (fun i => (-(p i).1,-(p i).2)) tag port G r (bar ∘ v) h := by
  intro p q
  have step (l : Fin 4) (A : Matrix (Fin 2) (Fin 2) L) (i j : Fin 2) :
      bar ((neroModeMatrix p q l * ((!![0,1;-1,0] : Matrix (Fin 2) (Fin 2) L) * A.map bar)) i j) =
      (neroModeMatrix q (fun t => (-(p t).1,-(p t).2)) l * A) i j := by
    have eq : q l = (-bar (p l).2, bar (p l).1) :=
      (exceptionNeroConcreteMate bar w hw hbar l).1
    fin_cases i <;> simp [neroModeMatrix,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,eq,hb] <;> ring
  simp only [neroModeTest,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,
    Matrix.of_apply,map_sum,map_mul,map_prod,step,Function.comp_apply]

#print axioms exceptionNeroModeMate
end Q484.Crystal
