import Q484.Crystal.ExceptionNeroFirstPhysicalScalar
namespace Q484.Crystal.NeroFirstCopy
open scoped Classical

theorem pairRealDeltaNe23 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero

theorem pairRealDeltaDet23 {I J : Type} {k d : ℕ}
    (w : J → Fin k → I × Fin 4) (first : Fin k) (e : Coord I J ≃ Fin d)
    (Ω₀ : Matrix (Fin 2) (Fin 2) ℂ)
    (Ω' : I × Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
    (h₀ : IsUnit Ω₀.det) (h' : ∀ l, IsUnit (Ω' l).det) :
    let δ := (2 * Real.pi * Complex.I : ℂ)
    δ ≠ 0 ∧ (receiveMatrix e δ (fun _ => δ • Ω₀⁻¹)).det ≠ 0 ∧
      (physical w first (fun l => δ • (Ω' l)⁻¹) e).det ≠ 0 := by
  intro δ
  have hd : δ ≠ 0 := pairRealDeltaNe23
  have aux (X : Matrix (Fin 2) (Fin 2) ℂ) (hx : IsUnit X.det) :
      (δ • X⁻¹).det ≠ 0 := by
    rw [Matrix.det_smul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact mul_ne_zero (pow_ne_zero _ hd) (inv_ne_zero hx.ne_zero)
  refine ⟨hd, ?_, ?_⟩
  · exact receiveMatrix_det_ne_zero e δ _ hd (fun _ => aux Ω₀ h₀)
  · exact firstPhysicalDet w first e _ (fun l => aux (Ω' l) (h' l))

#print axioms pairRealDeltaNe23
#print axioms pairRealDeltaDet23
end Q484.Crystal.NeroFirstCopy
