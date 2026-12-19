import Q484.Crystal.ExceptionNeroSquareMove

namespace Q484.Crystal
open MvPolynomial
variable {F K : Type} [Field F] [Field K]

noncomputable def neroSquarePolyVector (v : Fin 3 → Fin 2 → F) (i : Fin 3) :
    Fin 2 → MvPolynomial (Fin 3 × Fin 5) F :=
  let x : Fin 5 → MvPolynomial (Fin 3 × Fin 5) F := fun j => X (i,j)
  let a := C (v i 0) + x 4 * C (v i 1)
  let b := x 3 * a + C (v i 1)
  let c := a + x 2 * b
  let d := x 1 * c + b
  ![c + x 0 * d,d]

noncomputable def neroSquarePolynomial (α : Fin 3 → F) (v : Fin 3 → Fin 2 → F) :
    MvPolynomial (Fin 3 × Fin 5) F :=
  ∑ i, C (α i) * neroSquarePolyVector v i 0 * neroSquarePolyVector v i 1

theorem exceptionNeroSquareVectorEval (v : Fin 3 → Fin 2 → F)
    (τ : F →+* K) (z : Fin 3 × Fin 5 → K) (i : Fin 3) (r : Fin 2) :
    eval₂Hom τ z (neroSquarePolyVector v i r) =
      (fiveShears (fun j => z (i,j))).mulVec (fun j => τ (v i j)) r := by
  unfold fiveShears
  simp only [← Matrix.mulVec_mulVec]
  fin_cases r <;> simp [neroSquarePolyVector,upperShear,lowerShear,Matrix.mulVec,
    dotProduct,Fin.sum_univ_two]

theorem exceptionNeroSquarePolynomialEval (α : Fin 3 → F) (v : Fin 3 → Fin 2 → F)
    (τ : F →+* K) (z : Fin 3 × Fin 5 → K) :
    eval₂Hom τ z (neroSquarePolynomial α v) =
      ∑ i, τ (α i) * (fiveShears (fun j => z (i,j))).mulVec (fun j => τ (v i j)) 0 *
        (fiveShears (fun j => z (i,j))).mulVec (fun j => τ (v i j)) 1 := by
  simp only [neroSquarePolynomial,map_sum,map_mul,eval₂Hom_C,exceptionNeroSquareVectorEval]

theorem exceptionNeroSquarePolynomial (α : Fin 3 → F) (v : Fin 3 → Fin 2 → F)
    (τ : F →+* ℂ) (ha : α 0 ≠ 0) (hv : ∀ i, v i ≠ 0) :
    neroSquarePolynomial α v ≠ 0 := by
  let target : Fin 3 → Fin 2 → ℂ := fun i => ![1,if i = 0 then 1 else 0]
  have hn (i : Fin 3) : target i ≠ 0 := by
    intro h
    simpa [target] using congrFun h 0
  have hτ (i : Fin 3) : (fun j => τ (v i j)) ≠ 0 := by
    intro h
    apply hv i
    funext j
    apply τ.injective
    simpa using congrFun h j
  choose u hu using fun i => exceptionNeroSquareMove _ _ (hτ i) (hn i)
  have eval := exceptionNeroSquarePolynomialEval α v τ (fun p => u p.1 p.2)
  intro h
  rw [h,map_zero] at eval
  simp only [hu] at eval
  have e : (0 : ℂ) = τ (α 0) := by simpa [target] using eval
  exact ha (τ.injective (by rw [e.symm,map_zero]))

#print axioms exceptionNeroSquarePolynomialEval
#print axioms exceptionNeroSquarePolynomial
end Q484.Crystal
