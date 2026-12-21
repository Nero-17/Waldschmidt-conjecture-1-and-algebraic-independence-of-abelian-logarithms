import JPackMohajerUnique
namespace Q484.Unnumbered
open Matrix
variable {K : Type*} [Field K] [CharZero K]

theorem mohajer_exists_unique (F : Matrix (Fin 2) (Fin 2) K)
    (v : Fin 2 → K) (β : K) (h : v ᵥ* F = β • v)
    (hne : β ≠ F.trace - β) (hb : v 1 ≠ 0)
    (ht : Transcendental ℚ (v 0 / v 1)) :
    ∃! value : K, Transcendental ℚ value ∧
      F *ᵥ ![-(value / 12), -1] = (F.trace - β) • ![-(value / 12), -1] := by
  have ha : v 0 ≠ 0 := by
    intro hz
    rw [hz,zero_div] at ht
    exact ht (mem_algebraicClosure_iff.mp (algebraicClosure ℚ K).zero_mem)
  have h0 : v 0 * F 0 0 + v 1 * F 1 0 = β * v 0 := by
    simpa [Matrix.vecMul,dotProduct,Fin.sum_univ_two] using congrFun h 0
  have h1 : v 0 * F 0 1 + v 1 * F 1 1 = β * v 1 := by
    simpa [Matrix.vecMul,dotProduct,Fin.sum_univ_two] using congrFun h 1
  let value := -12 * v 1 / v 0
  have hc : -(value / 12) = v 1 / v 0 := by
    unfold value
    field_simp <;> ring
  have he : F *ᵥ ![-(value/12),-1] = (F.trace-β) • ![-(value/12),-1] := by
    rw [hc]
    funext i
    fin_cases i
    · simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.trace]
      field_simp
      linear_combination -h1
    · simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.trace]
      field_simp
      linear_combination h0
  obtain ⟨htr,_,_,hu⟩ := mohajer_unique_of_other_row F v β _ h hne hb ht value he
  exact ⟨value,⟨htr,he⟩,fun w hw => hu w hw.2⟩

end Q484.Unnumbered
