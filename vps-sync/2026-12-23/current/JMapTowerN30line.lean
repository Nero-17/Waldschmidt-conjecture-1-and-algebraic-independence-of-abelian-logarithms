import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace Q484.Height.N30
open Matrix

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Projective coordinates are algebraic when the first column is a scalar
multiple of a vector over the base. The same scaling normalizes both columns. -/
theorem normalize (P : Matrix (Fin 2) (Fin 2) L) (hp : IsUnit P.det)
    (u : Fin 2 → K) (t : L) (hu : ∀ i, P i 0 = t * algebraMap K L (u i)) :
    ∃ (c : L) (a : Fin 2 → K) (v : Fin 2 → L),
      c ≠ 0 ∧ (a 0 = 1 ∨ a 1 = 1) ∧ IsUnit (c • P).det ∧
      (∀ i, (c • P) i 0 = algebraMap K L (a i)) ∧
      (∀ i, (c • P) i 1 = v i) ∧
      (∀ X : Matrix (Fin 2) (Fin 2) L,
        (c • P)⁻¹ * X * (c • P) = P⁻¹ * X * P) := by
  obtain ⟨r,hr⟩ : ∃ r, P r 0 ≠ 0 := by
    by_contra! h
    apply hp.ne_zero
    simp [Matrix.det_fin_two,h]
  have hn : u r ≠ 0 := by
    intro hz
    apply hr
    simp [hu,hz]
  let c := (P r 0)⁻¹
  have hc : c ≠ 0 := inv_ne_zero hr
  letI : Invertible c := invertibleOfNonzero hc
  refine ⟨c, fun i => u i / u r, fun i => c * P i 1, hc, ?_, ?_, ?_, fun _ => rfl, ?_⟩
  · fin_cases r
    · exact Or.inl (div_self hn)
    · exact Or.inr (div_self hn)
  · rw [Matrix.det_smul]
    exact (isUnit_iff_ne_zero.mpr hc).pow _ |>.mul hp
  · intro i
    change (P r 0)⁻¹ * P i 0 = _
    rw [← div_eq_inv_mul, hu, hu, map_div₀]
    have ht : t ≠ 0 := by
      intro hz
      apply hr
      simp [hu,hz]
    exact mul_div_mul_left _ _ ht
  · intro X
    rw [Matrix.inv_smul P c hp, invOf_eq_inv, smul_mul_assoc,
      mul_smul_comm, smul_mul_assoc, smul_smul, mul_inv_cancel₀ hc, one_smul]

end Q484.Height.N30
