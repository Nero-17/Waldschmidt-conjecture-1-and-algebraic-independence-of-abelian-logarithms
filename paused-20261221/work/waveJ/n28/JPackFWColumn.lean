import JPackFWActual

namespace Q484.Unnumbered
open Matrix

theorem mohajer_column_of_other_row {K : Type*} [Field K] [CharZero K]
    (F : Matrix (Fin 2) (Fin 2) K) (v : Fin 2 → K) (t α value : K)
    (hl : v ᵥ* F = t • v)
    (hr : F *ᵥ ![-(value / 12), -1] = α • ![-(value / 12), -1])
    (hne : t ≠ α) (hv : v 1 ≠ 0) (ht : Transcendental ℚ (v 0 / v 1)) :
    12 * (v 0 / v 1) * value = -144 ∧ Transcendental ℚ value := by
  let u : Fin 2 → K := ![-(value / 12), -1]
  have he : dotProduct (v ᵥ* F) u = dotProduct v (F *ᵥ u) := by
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    <;> ring
  change F *ᵥ u = α • u at hr
  rw [hl, hr] at he
  have hz : (t - α) * dotProduct v u = 0 := by
    simp only [dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at he ⊢
    linear_combination he
  have hpair := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)
  have hmul : v 0 * value = -12 * v 1 := by
    rw [dotProduct, Fin.sum_univ_two] at hpair
    change v 0 * (-(value / 12)) + v 1 * (-1) = 0 at hpair
    linear_combination -12 * hpair
  have hv0 : value ≠ 0 := by
    intro h
    rw [h,mul_zero] at hmul
    exact (mul_ne_zero (by norm_num : (-12 : K) ≠ 0) hv) hmul.symm
  have heq : v 0 / v 1 = -12 / value := by
    rw [div_eq_div_iff hv hv0]
    exact hmul
  constructor
  · rw [heq, mul_assoc, div_mul_cancel₀ _ hv0]
    norm_num
  · intro h
    apply ht
    rw [heq]
    have h12 : IsAlgebraic ℚ (-12 : K) := by
      have ha : IsAlgebraic ℚ (algebraMap ℚ K (-12 : ℚ)) := isAlgebraic_algebraMap _
      simpa using ha
    apply mem_algebraicClosure_iff.mp
    exact (algebraicClosure ℚ K).div_mem (mem_algebraicClosure_iff.mpr h12)
      (mem_algebraicClosure_iff.mpr h)

end Q484.Unnumbered
