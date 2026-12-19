import Q484.Crystal.ExceptionNeroFirstCrystalPair

namespace Q484.Crystal

theorem firstShortIntertwine {K : Type} [Field K] (π u : K) (hπ : π ≠ 0) :
    (!![π⁻¹, 0; π⁻¹, π] : Matrix (Fin 2) (Fin 2) K) *
        !![u, 0; -u * ((1-u)/π^2), u^2] =
    !![u, 0; 0, u^2] * !![π⁻¹, 0; π⁻¹, π] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

#print axioms firstShortIntertwine
end Q484.Crystal
