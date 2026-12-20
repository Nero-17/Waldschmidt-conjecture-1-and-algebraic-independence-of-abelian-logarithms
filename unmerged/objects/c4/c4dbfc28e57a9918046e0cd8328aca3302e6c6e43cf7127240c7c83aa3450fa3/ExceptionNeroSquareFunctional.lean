import Q484.Readout.Continuous
namespace Q484.Crystal
open Q484.Readout Matrix

def neroSquareFunctional {d : ℕ} (R : Matrix (Fin 2) (Fin d) ℚ)
    (b : Matrix (Fin 2) (Fin 2) ℚ) (w : Fin 2 → Fin d) : ℚ :=
  ∑ i, ∑ j, b i j * (R i (w 0) * R j (w 1))

theorem exceptionNeroSquareFunctional {d : ℕ} (R : Matrix (Fin 2) (Fin d) ℚ)
    (b : Matrix (Fin 2) (Fin 2) ℚ) (v : Fin d → ℂ) :
    continuousRationalFunctional ℂ (neroSquareFunctional R b)
      (fun w => v (w 0) * v (w 1)) =
    ∑ i, ∑ j, (b i j : ℂ) *
      (((R.map (Rat.castHom ℂ)).mulVec v i) * ((R.map (Rat.castHom ℂ)).mulVec v j)) := by
  have split (i j : Fin 2) :
      (R.map (Rat.castHom ℂ)).mulVec v i * (R.map (Rat.castHom ℂ)).mulVec v j =
      ∑ w : Fin 2 → Fin d, ((R i (w 0) : ℂ) * v (w 0)) * ((R j (w 1) : ℂ) * v (w 1)) := by
    simpa [Fin.prod_univ_two,Matrix.mulVec,dotProduct] using
      (Fintype.prod_sum (κ := fun _ : Fin 2 => Fin d)
        (fun r s => (R (![i,j] r) s : ℂ) * v s))
  change (∑ w : Fin 2 → Fin d, (neroSquareFunctional R b w : ℂ) * (v (w 0) * v (w 1))) = _
  simp only [neroSquareFunctional,Rat.cast_sum,Rat.cast_mul,Finset.sum_mul,split,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro w _
  ring

#print axioms exceptionNeroSquareFunctional
end Q484.Crystal
