import Q484.Crystal.ExceptionNeroRealizationSource

namespace Q484.Crystal.NeroFirstCopy
open scoped Classical
variable {I J R : Type} [CommRing R] {k d : ℕ}
    (w : J → Fin k → I × Fin 4) (first : Fin k) (e : Coord I J ≃ Fin d)

theorem sourceUnit :
    physical w first (fun _ => (1 : Matrix (Fin 2) (Fin 2) R)) e = 1 := by
  ext r s
  obtain ⟨r,rfl⟩ := e.surjective r
  obtain ⟨s,rfl⟩ := e.surjective s
  simp only [physical, Matrix.of_apply, e.symm_apply_apply, Matrix.one_apply, e.apply_eq_iff_eq]
  rcases r with u | ⟨l,a⟩ <;> rcases s with v | ⟨m,b⟩
  · cases u
    cases v
    simp [block]
  · simp [block]
  · simp [block]
  · by_cases h : l = m
    · subst m
      simp [block, Matrix.one_apply]
    · simp [block, h]

theorem sourceAction [Fintype I] [Fintype J]
    (U : I × Fin 4 → Matrix (Fin 2) (Fin 2) R)
    (x : Fin d → R) (a : Label I J) (i : Fin 2) :
    (physical w first U e).mulVec x (e (.inr (a,i))) =
      (U (original w first a)).mulVec (fun j => x (e (.inr (a,j)))) i := by
  simp only [Matrix.mulVec,dotProduct]
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [physical,block,ite_mul,Finset.sum_ite_eq]

theorem sourceActionScalar [Fintype I] [Fintype J]
    (U : I × Fin 4 → Matrix (Fin 2) (Fin 2) R) (x : Fin d → R) :
    (physical w first U e).mulVec x (e (.inl ())) = x (e (.inl ())) := by
  simp only [Matrix.mulVec,dotProduct]
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  simp [physical,block]

theorem sourceActionMul [Fintype I] [Fintype J]
    (U V : I × Fin 4 → Matrix (Fin 2) (Fin 2) R) :
    physical w first (fun a => U a * V a) e =
      physical w first U e * physical w first V e := by
  ext i j
  obtain ⟨i,rfl⟩ := e.surjective i
  change _ = (physical w first U e).mulVec (fun t => physical w first V e t j) _
  rcases i with u | ⟨a,r⟩
  · cases u
    rw [sourceActionScalar]
    cases hj : e.symm j <;> simp [physical,block,hj]
  · rw [sourceAction]
    rcases hj : e.symm j with v | ⟨b,s⟩
    · simp [physical,block,hj,Matrix.mulVec,dotProduct]
    · by_cases h : a = b
      · subst b
        simp [physical,block,hj,Matrix.mulVec,dotProduct,Matrix.mul_apply]
      · simp [physical,block,hj,Matrix.mulVec,dotProduct,h]

end Q484.Crystal.NeroFirstCopy
