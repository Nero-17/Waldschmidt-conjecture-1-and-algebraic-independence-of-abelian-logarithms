import JPackFWColumn
namespace Q484.Unnumbered
open Matrix
variable {K : Type*} [Field K] [CharZero K]

theorem mohajer_unique_of_other_row
    (F : Matrix (Fin 2) (Fin 2) K) (v : Fin 2 → K) (t α : K)
    (hl : v ᵥ* F = t • v) (hne : t ≠ α)
    (hv : v 1 ≠ 0) (ht : Transcendental ℚ (v 0 / v 1))
    (value : K) (hr : F *ᵥ ![-(value / 12), -1] = α • ![-(value / 12), -1]) :
    Transcendental ℚ value ∧
    (F 1 0 ≠ 0 → value = 12 * (α - F 1 1) / F 1 0) ∧
    (F 0 0 ≠ α → value = -12 * F 0 1 / (F 0 0 - α)) ∧
    ∀ w : K, F *ᵥ ![-(w / 12), -1] = α • ![-(w / 12), -1] → w = value := by
  obtain ⟨hm,htr⟩ := mohajer_column_of_other_row F v t α value hl hr hne hv ht
  refine ⟨htr,?_,?_,?_⟩
  · intro h10
    have h1 := congrFun hr 1
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two] at h1
    apply (eq_div_iff h10).2
    linear_combination -12 * h1
  · intro h00
    have h0 := congrFun hr 0
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two] at h0
    apply (eq_div_iff (sub_ne_zero.mpr h00)).2
    linear_combination -12 * h0
  · intro w hw
    have he := (mohajer_column_of_other_row F v t α w hl hw hne hv ht).1
    have hn : 12 * (v 0 / v 1) ≠ 0 := by
      intro hz
      rw [hz,zero_mul] at hm
      norm_num at hm
    exact mul_left_cancel₀ hn (he.trans hm.symm)

end Q484.Unnumbered
