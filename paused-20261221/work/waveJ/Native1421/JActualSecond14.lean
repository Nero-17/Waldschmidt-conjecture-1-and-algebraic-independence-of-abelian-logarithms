import JActual14
namespace Q484.Native1421
theorem emptyAbelianMatrixRank {J K : Type} [Fintype J] [Field K]
    (M : Matrix (Fin 0) J K) : M.rank = 0 := by
  have hM : M = 0 := by
    ext i j
    exact Fin.elim0 i
  rw [hM, Matrix.rank_zero]

theorem emptyAbelianToricTrdeg {J K E : Type} [Fintype J] [Field K] [Field E]
    [Algebra K E] {t : ℕ} (M : Matrix (Fin 0) J K)
    (x : Fin 0 → E) (w : Fin t → E) (r : ℕ)
    (h : Algebra.trdeg K (IntermediateField.adjoin K (Set.range (Sum.elim x w))) =
      ↑(M.rank + r)) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range w)) = ↑r := by
  rw [emptyAbelianMatrixRank M] at h
  exact emptyAbelianTrdeg x w h
end Q484.Native1421
