import Mathlib

namespace Q484.Crystal.NeroFirstCopy

theorem firstCMColumns {L : Type} [Field L] [CharZero L]
    (C : Matrix (Fin 2) (Fin 2) ℚ) (hC : C*C = (-3 : ℚ) • 1)
    (w : L) (bar : L ≃+* L) (hbar : bar w = -w) (hw : w^2 = -3) :
    ∃ a b : L, let P := !![a,bar a;b,bar b]
      P.det ≠ 0 ∧ C.map (Rat.castHom L) * P = P * !![w,0;0,-w] := by
  have h₀ := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 0 0) hC
  have h₁ := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 1 0) hC
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h₀ h₁
  have hn : C 1 0 ≠ 0 := by
    intro hz
    rw [hz,mul_zero,add_zero] at h₀
    nlinarith [sq_nonneg (C 0 0)]
  have h₀' : (C 0 0 : L) * C 0 0 + (C 0 1 : L) * C 1 0 = -3 := by
    exact_mod_cast h₀
  have h₁' : (C 1 0 : L) * C 0 0 + (C 1 1 : L) * C 1 0 = 0 := by
    exact_mod_cast h₁
  have hn' : (C 1 0 : L) ≠ 0 := by exact_mod_cast hn
  have hw' : w ≠ 0 := by
    intro hz
    rw [hz] at hw
    norm_num at hw
  refine ⟨(C 0 0 : L) + w, (C 1 0 : L), ?_⟩
  dsimp only
  rw [map_add,hbar,map_ratCast,map_ratCast]
  constructor
  · rw [Matrix.det_fin_two]
    change ((C 0 0 : L) + w) * (C 1 0 : L) - ((C 0 0 : L) + -w) * (C 1 0 : L) ≠ 0
    rw [← sub_mul, show (C 0 0 : L) + w - ((C 0 0 : L) + -w) = 2*w by ring]
    exact mul_ne_zero (mul_ne_zero (show (2 : L) ≠ 0 by norm_num) hw') hn'
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination h₀' - hw | linear_combination h₁'

#print axioms firstCMColumns
end Q484.Crystal.NeroFirstCopy
