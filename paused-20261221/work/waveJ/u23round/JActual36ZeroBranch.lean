import Q484.Rank.BranchShift
namespace Q484.Rank
open MvPolynomial
theorem actual36_zero_branch {K L : Type} [Field K] [Field L] [Algebra K L]
    {n t : ℕ} (v : Fin t → ℚ) [CharZero K] (b : K)
    (hb : algebraMap K L b = 0) (I : Ideal (MvPolynomial (Fin n ⊕ Fin t) K)) :
    Ideal.comap (branchShift (Sum.elim (0 : Fin n → K) (fun i => (v i : K) * b))).toAlgHom I = I := by
  have hz : b = 0 := (algebraMap K L).injective (hb.trans (map_zero _).symm)
  have hid : (branchShift (Sum.elim (0 : Fin n → K) (fun i => (v i : K) * b))).toAlgHom =
      AlgHom.id K (MvPolynomial (Fin n ⊕ Fin t) K) := by
    ext i : 1
    change branchShift _ (X i) = X i
    cases i <;> simp [branchShift_X, hz]
  rw [hid]
  rfl
end Q484.Rank
