import Q484.Crystal.ExceptionNeroFirstPreserve
namespace Q484.Crystal.NeroFirstCopy
open Classical
theorem receiveMatrix_det_ne_zero {I J K : Type} [Field K] {d : ℕ}
    (e : Coord I J ≃ Fin d) (c : K) (G : Label I J → Matrix (Fin 2) (Fin 2) K)
    (hc : c ≠ 0) (hG : ∀ l, (G l).det ≠ 0) : (receiveMatrix e c G).det ≠ 0 := by
  letI : Fintype (Label I J) := Fintype.ofInjective (fun l : Label I J => e (.inr (l,0)))
    (by intro a b h; exact congrArg Prod.fst (Sum.inr.inj (e.injective h)))
  have inv : receiveMatrix e c G * receiveMatrix e c⁻¹ (fun l => (G l)⁻¹) = 1 := by
    ext a b
    obtain ⟨a,rfl⟩ := e.surjective a
    obtain ⟨b,rfl⟩ := e.surjective b
    rw [Matrix.mul_apply, ← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_prod_type]
    rcases a with _ | ⟨l,i⟩ <;> rcases b with _ | ⟨m,j⟩
    · simp [receiveMatrix, hc]
    · simp [receiveMatrix, Matrix.one_apply]
    · simp [receiveMatrix, Matrix.one_apply]
    · rw [Finset.sum_eq_single l]
      · by_cases he : l = m
        · subst m
          have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) K => A i j)
            (Matrix.mul_nonsing_inv (G l) (isUnit_iff_ne_zero.mpr (hG l)))
          simp only [Matrix.mul_apply, Matrix.one_apply] at h
          simpa [receiveMatrix, Matrix.one_apply] using h
        · simp [receiveMatrix, Matrix.one_apply, he]
      · intro b _ hb
        simp [receiveMatrix, Ne.symm hb]
      · simp
  have h := congrArg Matrix.det inv
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact left_ne_zero_of_mul_eq_one h
#print axioms receiveMatrix_det_ne_zero
end Q484.Crystal.NeroFirstCopy

