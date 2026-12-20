import Q484.Crystal.ExceptionNeroThree
namespace Q484.Crystal
open Q484.CrystalFull Q484.JointCrystal MvPolynomial

def neroEvenEntry {K : Type} [Field K] {s : ℕ} (B : Fin s → Frame K)
    (t : Fin s × Fin 3) : K :=
  ![B t.1 0 0 * B t.1 0 0, B t.1 0 0 * B t.1 0 1, B t.1 0 0 * B t.1 1 0] t.2

theorem neroEvenRelation (k : Type) [Field k] {K : Type} [Field K] [Algebra k K]
    {s : ℕ} (B : Fin s → Frame K) (F : IntermediateField k K)
    (low : Algebra.trdeg k F < ((3*s : ℕ) : Cardinal))
    (det : ∀ i, (B i).det = 1)
    (P Q : Fin s → Frame K)
    (hp : ∀ i, B i * P i = !![(0:K),0;1,0] * B i)
    (hq : ∀ i, B i * Q i = !![(1:K),0;0,0] * B i)
    (pm : ∀ i a b, P i a b ∈ F) (qm : ∀ i a b, Q i a b ∈ F) :
    ∃ p : MvPolynomial (Fin s × Fin 3) k, p ≠ 0 ∧ aeval (neroEvenEntry B) p = 0 := by
  have mem : ∀ t, neroEvenEntry B t ∈ F := by
    rintro ⟨i,j⟩
    have h := det i
    rw [Matrix.det_fin_two] at h
    have step (R T : Frame K) (eq : B i * R = T * B i) (l : Fin 2) :
        R 1 l = B i 0 0 * (T * B i) 1 l - B i 1 0 * (T * B i) 0 l := by
      rw [← eq, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      linear_combination -R 1 l * h
    have p := step _ _ (hp i)
    have q := step _ _ (hq i)
    simp [Matrix.mul_apply, Fin.sum_univ_two] at p q
    fin_cases j
    · change B i 0 0 * B i 0 0 ∈ F
      simpa [p] using pm i 1 0
    · change B i 0 0 * B i 0 1 ∈ F
      simpa [p] using pm i 1 1
    · change B i 0 0 * B i 1 0 ∈ F
      simpa [q,mul_comm] using F.neg_mem (qm i 1 0)
  by_contra! bad
  have hi : AlgebraicIndependent k (neroEvenEntry B) :=
    algebraicIndependent_iff.mpr fun p h => Classical.byContradiction fun hn => bad p hn h
  let y := fun t => (⟨neroEvenEntry B t, mem t⟩ : F)
  have hy : AlgebraicIndependent k y := AlgebraicIndependent.of_comp F.val hi
  apply low.not_ge
  simpa [Fintype.card_prod, Nat.mul_comm] using hy.cardinalMk_le_trdeg

#print axioms neroEvenRelation
end Q484.Crystal
