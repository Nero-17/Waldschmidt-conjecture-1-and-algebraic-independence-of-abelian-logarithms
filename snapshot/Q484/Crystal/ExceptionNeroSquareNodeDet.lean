import Q484.Crystal.ExceptionNeroSquareNode

namespace Q484.Crystal
open MvPolynomial
variable {d₀ : ℕ} {F K : Type} [Field F] [CharZero F] [Field K]

theorem exceptionNeroSquareBlockDet (E : Fin 3 → Matrix (Fin d₀) (Fin 2) K)
    (P : Fin 3 → Matrix (Fin 2) (Fin d₀) K)
    (B : Fin 3 → Matrix (Fin 2) (Fin 2) K)
    (hp : ∀ i j, P i * E j = if i = j then 1 else 0)
    (hb : ∀ i, (B i).det = 1) :
    (neroSquareBlock E P B).det = 1 := by
  let A := fun i => E i * (B i - 1) * P i
  have single (i : Fin 3) : (1 + A i).det = 1 := by
    unfold A
    rw [Matrix.det_one_add_mul_comm,← Matrix.mul_assoc,hp,if_pos rfl,
      Matrix.one_mul,add_comm (1 : Matrix (Fin 2) (Fin 2) K),sub_add_cancel,hb]
  have cross (i j : Fin 3) (h : i ≠ j) : A i * A j = 0 := by
    unfold A
    rw [Matrix.mul_assoc (E i * (B i - 1)),← Matrix.mul_assoc (P i),
      ← Matrix.mul_assoc (P i),hp,if_neg h,Matrix.zero_mul,Matrix.zero_mul,Matrix.mul_zero]
  suffices ∀ s : Finset (Fin 3), (1 + ∑ i ∈ s, A i).det = 1 from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hzero : A i * (∑ j ∈ s, A j) = 0 := by
      rw [Matrix.mul_sum]
      exact Finset.sum_eq_zero fun j hj => cross i j (fun e => hi (e.symm ▸ hj))
    have hprod : 1 + ∑ j ∈ insert i s, A j = (1 + A i) * (1 + ∑ j ∈ s, A j) := by
      rw [Finset.sum_insert hi,Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,
        Matrix.mul_one,hzero]
      abel
    rw [hprod,Matrix.det_mul,single,ih,one_mul]

theorem exceptionNeroSquareNodeDet (E : Fin 3 → Matrix (Fin d₀) (Fin 2) ℚ)
    (P : Fin 3 → Matrix (Fin 2) (Fin d₀) ℚ)
    (hp : ∀ i j, P i * E j = if i = j then 1 else 0)
    (τ : F →+* K) (Γ : Fin 3 × Fin 5 → K) :
    ((neroSquareNode F E P).map (eval₂Hom τ Γ)).det = 1 := by
  let f := τ.comp (Rat.castHom F)
  have lift (i j : Fin 3) : (P i).map f * (E j).map f = if i = j then 1 else 0 := by
    rw [← Matrix.map_mul,hp]
    split <;> ext x y <;> by_cases hxy : x = y <;> simp [Matrix.one_apply,hxy]
  have hc {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) :
      (A.map (fun q => C (q : F))).map (eval₂Hom τ Γ) = A.map f := by
    ext i j
    simp [f]
  rw [neroSquareNode,exceptionNeroSquareBlockMap]
  simp only [hc,exceptionNeroSquareShears,eval₂Hom_X']
  exact exceptionNeroSquareBlockDet _ _ _ lift (fun _ => fiveShears_det _)

#print axioms exceptionNeroSquareBlockDet
#print axioms exceptionNeroSquareNodeDet
end Q484.Crystal
