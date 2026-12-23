import Q484.Arch.TracePolynomial

namespace Q484.Projection
open MvPolynomial

variable {K H : Type*} [Field K] [CharZero K] {m : ℕ}

private theorem n6DetDegreeBound (A : Matrix (Fin m) (Fin m) (MvPolynomial H K))
    (D : ℕ) (hA : ∀ i k, (A i k).totalDegree ≤ D) :
    A.det.totalDegree ≤ m * D := by
  classical
  rw [Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro σ _
  apply (totalDegree_mul _ _).trans
  rw [← map_intCast (C : K →+* MvPolynomial H K), totalDegree_C, zero_add]
  apply (totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ _i : Fin m, D := Finset.sum_le_sum fun i _ => hA (σ i) i
    _ = _ := by simp

/-- The trace matrix and all its cofactors are fixed before the order and
trace vector are chosen. The cofactor expansion gives a uniform additive loss. -/
theorem n6TraceCofactorDegrees (A : Matrix (Fin m) (Fin m) (MvPolynomial H K))
    (a : ℕ) (hA : ∀ i k, (A i k).totalDegree ≤ 2 * a) :
    A.det.totalDegree ≤ m * (2 * a) ∧
    (∀ i k, (A.adjugate i k).totalDegree ≤ (m - 1) * (2 * a)) ∧
    ∀ (M : ℕ) (v : Fin m → MvPolynomial H K),
      (∀ k, (v k).totalDegree ≤ M + a) →
      ∀ i, (∑ k, A.adjugate i k * v k).totalDegree ≤ (m - 1) * (2 * a) + M + a := by
  classical
  have hadj : ∀ i k, (A.adjugate i k).totalDegree ≤ (m - 1) * (2 * a) := by
    cases m with
    | zero => intro i; exact Fin.elim0 i
    | succ n =>
      intro i j
      rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
      apply (totalDegree_mul _ _).trans
      have hs (r : ℕ) : ((-1 : MvPolynomial H K) ^ r).totalDegree = 0 := by
        rw [show (-1 : MvPolynomial H K) ^ r = C ((-1 : K) ^ r) by simp, totalDegree_C]
      rw [hs, zero_add]
      exact n6DetDegreeBound (m := n) (A.submatrix j.succAbove i.succAbove)
        (2 * a) (fun k l => hA (j.succAbove k) (i.succAbove l))
  refine ⟨n6DetDegreeBound A _ hA, hadj, ?_⟩
  intro M v hv i
  apply totalDegree_finsetSum_le
  intro k _
  rw [Nat.add_assoc ((m - 1) * (2 * a)) M a]
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (hadj i k) (hv k))

#print axioms n6TraceCofactorDegrees
end Q484.Projection
