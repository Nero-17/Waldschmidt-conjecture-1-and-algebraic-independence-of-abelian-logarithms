import Q484.Crystal.ExceptionNeroEvenNonzero

namespace Q484.Crystal
open Q484.CrystalFull Q484.JointCrystal MvPolynomial

/-- Only the two distinguished quaternion operators enter the obstruction.
The sign of the second one is fixed by J e₁ = -e₂. -/
theorem exceptionNeroEvenQuaternion (k : Type) [Field k] [CharZero k]
    {K : Type} [Field K] [Algebra k K] {s : ℕ}
    (B : Fin s → Frame K) (F : IntermediateField k K)
    (low : Algebra.trdeg k F < ((3*s : ℕ) : Cardinal))
    (det : ∀ i, (B i).det = 1) (z w : K) (hz : z ∈ F) (hw : w ∈ F) (hne : z ≠ w)
    (C J : Fin s → Frame K)
    (hc : ∀ i, B i * C i = !![z,0;0,w] * B i)
    (hj : ∀ i, B i * J i = !![(0:K),1;-1,0] * B i)
    (cm : ∀ i a b, C i a b ∈ F) (jm : ∀ i a b, J i a b ∈ F) :
    ∃ p : MvPolynomial (Fin s × Fin 3) k, aeval (neroEvenEntry B) p = 0 ∧
      ∃ Y : Fin s → Frame k, (∀ i, (Y i).det = 1) ∧ eval (neroEvenEntry Y) p ≠ 0 := by
  let Q := fun i => (z-w)⁻¹ • (C i - w • (1 : Frame K))
  let P := fun i => -(J i * Q i)
  have qm (i : Fin s) (a b : Fin 2) : Q i a b ∈ F := by
    change (z-w)⁻¹ * (C i a b - w * (1 : Frame K) a b) ∈ F
    refine F.mul_mem (F.inv_mem (F.sub_mem hz hw)) (F.sub_mem (cm i a b) (F.mul_mem hw ?_))
    rw [Matrix.one_apply]
    split <;> simp
  have pm (i : Fin s) (a b : Fin 2) : P i a b ∈ F := by
    change -((J i * Q i) a b) ∈ F
    apply F.neg_mem
    rw [Matrix.mul_apply]
    exact F.sum_mem fun l _ => F.mul_mem (jm i a l) (qm i l b)
  have hq (i : Fin s) : B i * Q i = !![(1:K),0;0,0] * B i := by
    have eq : !![z,0;0,w] - w • (1 : Frame K) = (z-w) • !![(1:K),0;0,0] := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp
    unfold Q
    rw [mul_smul_comm, mul_sub, hc, mul_smul_comm, mul_one]
    have aux := congrArg (fun R : Frame K => R * B i) eq
    simp only [sub_mul, smul_mul_assoc, one_mul] at aux
    rw [aux, inv_smul_smul₀ (sub_ne_zero.mpr hne)]
  have hp (i : Fin s) : B i * P i = !![(0:K),0;1,0] * B i := by
    have eq : -(!![(0:K),1;-1,0] * !![(1:K),0;0,0]) = !![(0:K),0;1,0] := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    unfold P
    rw [mul_neg, ← mul_assoc, hj, mul_assoc, hq, ← mul_assoc, ← neg_mul, eq]
  obtain ⟨p,hn,hp'⟩ := neroEvenRelation k B F low det P Q hp hq pm qm
  exact ⟨p,hp',neroEvenNonzero p hn⟩

#print axioms exceptionNeroEvenQuaternion
end Q484.Crystal
