import Q484.Crystal.ExceptionFourCayley
namespace Q484.Crystal
open Q484.CrystalFull
variable {K : Type} [Field K] [CharZero K]

theorem fourCayleyTransform (s : K) (hs : s^2 = -3) (u : Fin 3 → K)
    (hd : fourCayleyDen u ≠ 0) :
    let U : Frame K := !![s*u 0,u 1+s*u 2;-u 1+s*u 2,-s*u 0]
    U.trace = 0 ∧ (1-U).det = fourCayleyDen u ∧
      fourCayley s u = (1+U)*(1-U)⁻¹ := by
  intro U
  have d : (1-U).det = fourCayleyDen u := by
    simp [U, Matrix.det_fin_two, fourCayleyDen]
    linear_combination -(u 0 ^ 2 + u 2 ^ 2) * hs
  refine ⟨by simp [U,Matrix.trace,Matrix.diag,Fin.sum_univ_two],d,?_⟩
  have hu : IsUnit (1-U).det := isUnit_iff_ne_zero.mpr (d ▸ hd)
  have e : fourCayley s u * (1-U) = (1+U) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_two,fourCayley,fourCayleyNum,U] <;>
      field_simp <;> unfold fourCayleyDen <;> ring_nf
    all_goals simp only [hs] <;> ring
  rw [← e, mul_assoc, Matrix.mul_nonsing_inv _ hu, mul_one]

#print axioms fourCayleyTransform
end Q484.Crystal
