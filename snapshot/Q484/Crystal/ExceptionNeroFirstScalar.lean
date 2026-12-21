import Q484.Crystal.ExceptionNeroFirstArrow

namespace Q484.Crystal.NeroFirstCopy
open Classical Q484.Tensor

theorem firstAct_cancel {I J : Type} {k : ℕ} (w : J → Fin k → I × Fin 4)
    (U : I → Matrix (Fin 2) (Fin 2) ℂ) (hu : ∀ i, (U i).det ≠ 0)
    (a : ℂ) (x : J × (Fin k → Fin 2) → ℂ) :
    firstAct w (fun i => a • (U i)⁻¹) (firstAct w U x) = a^k • x := by
  have h : (fun l : I × Fin 4 => (a • (U l.1)⁻¹) * U l.1) =
      (fun _ => a • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    funext l
    rw [smul_mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hu l.1))]
  funext ⟨j,b⟩
  change (localTensor w (fun l => a • (U l.1)⁻¹) j).mulVec
    ((localTensor w (fun l => U l.1) j).mulVec (fun c => x (j,c))) b = _
  rw [Matrix.mulVec_mulVec, ← localTensor_mul, h]
  change (tensorMatrix k (a • (1 : Matrix (Fin 2) (Fin 2) ℂ))).mulVec
    (fun c => x (j,c)) b = _
  have hs : tensorMatrix k (a • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      a^k • tensorMatrix k (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    simp only [tensorMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hs, tensorMatrix_one, Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

end Q484.Crystal.NeroFirstCopy
