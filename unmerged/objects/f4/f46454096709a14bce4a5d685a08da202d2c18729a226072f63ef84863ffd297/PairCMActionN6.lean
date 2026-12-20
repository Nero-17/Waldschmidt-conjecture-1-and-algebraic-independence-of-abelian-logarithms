import Q484.Crystal.ExceptionNeroFirstCMSquare
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 900000

theorem pairCMActionN6 (Ω : Matrix (Fin 2) (Fin 2) ℂ) (hΩ : Ω.det ≠ 0)
    (ζ : ℂ) (hζ : ζ^2 + ζ + 1 = 0)
    (lattice : ∀ j, ∃ a b : ℤ,
      Ω 0 0 * a + Ω 0 1 * b = ζ * Ω 0 j ∧
      Ω 1 0 * a + Ω 1 1 * b = ζ^2 * Ω 1 j) :
    ∃ R : Matrix (Fin 2) (Fin 2) ℤ,
      let C := (1 : Matrix (Fin 2) (Fin 2) ℚ) + (2 : ℚ) • R.map (Int.castRingHom ℚ)
      C*C = (-3 : ℚ) • 1 ∧
      !![1+2*ζ,0;0,-(1+2*ζ)] * Ω = Ω * C.map (Rat.castHom ℂ) := by
  choose a b ha hb using lattice
  let R : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j => ![a j,b j] i
  refine ⟨R,?_⟩
  intro C
  have hz : (1+2*ζ)^2 = -3 := by linear_combination 4 * hζ
  suffices cm : !![1+2*ζ,0;0,-(1+2*ζ)] * Ω = Ω * C.map (Rat.castHom ℂ) from
    ⟨firstCMSquare Ω C _ hz hΩ cm,cm⟩
  have h (j : Fin 2) : Ω 1 0 * (a j : ℂ) + Ω 1 1 * (b j : ℂ) = (-1-ζ) * Ω 1 j := by
    rw [hb, show ζ^2 = -1-ζ by linear_combination hζ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,C,R,Matrix.one_apply]
  · linear_combination -2 * ha 0
  · linear_combination -2 * ha 1
  · linear_combination -2 * h 0
  · linear_combination -2 * h 1

#print axioms pairCMActionN6
end Q484.Crystal.NeroFirstCopy
