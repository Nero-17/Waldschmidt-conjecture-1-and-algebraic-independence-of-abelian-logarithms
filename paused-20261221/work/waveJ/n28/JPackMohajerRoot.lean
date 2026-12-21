import JPackMohajerUnique
namespace Q484.Unnumbered
open Matrix

theorem mohajer_from_characteristic_root {K : Type*} [Field K] [CharZero K]
    (F : Matrix (Fin 2) (Fin 2) K) (v : Fin 2 → K) (t α : K)
    (hl : v ᵥ* F = t • v) (hne : t ≠ α)
    (hv : v 1 ≠ 0) (ht : Transcendental ℚ (v 0 / v 1))
    (hchar : α ^ 2 - F.trace * α + F.det = 0) :
    ∃! w : K, Transcendental ℚ w ∧
      F *ᵥ ![-(w / 12), -1] = α • ![-(w / 12), -1] := by
  have hv0 : v 0 ≠ 0 := by
    intro h
    apply ht
    rw [h,zero_div]
    exact isAlgebraic_zero
  have hc := hchar
  rw [Matrix.trace_fin_two,Matrix.det_fin_two] at hc
  have hex : ∃ w : K, F *ᵥ ![-(w / 12), -1] = α • ![-(w / 12), -1] := by
    by_cases h10 : F 1 0 = 0
    · have h0 := congrFun hl 0
      simp [Matrix.vecMul,dotProduct,Fin.sum_univ_two,h10] at h0
      have he : F 0 0 = t := by
        apply mul_left_cancel₀ hv0
        simpa [mul_comm] using h0
      have hne' : F 0 0 - α ≠ 0 := sub_ne_zero.mpr (by rw [he]; exact hne)
      have h11 : F 1 1 = α := by
        apply mul_left_cancel₀ hne'
        rw [h10] at hc
        linear_combination hc
      refine ⟨-12 * F 0 1 / (F 0 0 - α),?_⟩
      funext i
      fin_cases i
      · simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
        field_simp
        <;> ring
      · simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,h10,h11]
    · refine ⟨12 * (α - F 1 1) / F 1 0,?_⟩
      funext i
      fin_cases i
      · simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
        field_simp
        linear_combination hc
      · simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
        field_simp
        <;> ring
  obtain ⟨w,hw⟩ := hex
  obtain ⟨htr,_,_,hu⟩ := mohajer_unique_of_other_row F v t α hl hne hv ht w hw
  exact ⟨w,⟨htr,hw⟩,fun y hy => hu y hy.2⟩

end Q484.Unnumbered
