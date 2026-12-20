import Q484.Crystal.ExceptionNeroFirstPreserve
namespace Q484.Crystal.NeroFirstCopy
open Classical
set_option maxHeartbeats 1800000

theorem receiveMatrix_det_one {I J K : Type} [Fintype I] [Fintype J] [Field K] {d : ℕ}
    (e : Coord I J ≃ Fin d) (G : Label I J → Matrix (Fin 2) (Fin 2) K)
    (hG : ∀ l, (G l).det = 1) : (receiveMatrix e 1 G).det = 1 := by
  let t := Equiv.sumCongr (Equiv.refl Unit) (Equiv.prodComm (Label I J) (Fin 2))
  let D := Matrix.fromBlocks (1 : Matrix Unit Unit K) 0 0 (Matrix.blockDiagonal G)
  have h : receiveMatrix e 1 G = D.submatrix (e.symm.trans t) (e.symm.trans t) := by
    ext i j
    simp only [receiveMatrix,Matrix.of_apply,Matrix.submatrix_apply,Equiv.trans_apply]
    rcases e.symm i with a | ⟨l,b⟩ <;> rcases e.symm j with c | ⟨m,r⟩ <;>
      simp [D,t,Matrix.blockDiagonal_apply,Matrix.one_apply] <;> split_ifs <;> grind
  rw [h, Matrix.det_submatrix_equiv_self]
  simp [D,Matrix.det_fromBlocks_zero₂₁,Matrix.det_blockDiagonal,hG]
#print axioms receiveMatrix_det_one
end Q484.Crystal.NeroFirstCopy
