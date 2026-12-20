import Mathlib

namespace Q484.Tensor

def rectFive (H : ℤ) (j : Fin 5) (k : Fin 3 × Fin 3) : ℤ :=
  ![![1,0,0,0,0], ![0,1,0,0,0], ![0,0,1,0,0],
    ![0,1,0,0,0], ![0,0,0,0,H], ![0,0,0,0,1],
    ![0,0,1,0,0], ![0,0,0,0,1], ![0,0,0,1,0]]
    (⟨3*k.1.val+k.2.val, by omega⟩ : Fin 9) j

theorem rectFive_basis (H : ℤ) (x : Fin 3 × Fin 3 → ℤ) :
    ((∀ i j, x (i,j) = x (j,i)) ∧ x (1,1) = H*x (1,2)) ↔
      ∃! c : Fin 5 → ℤ, ∀ k, x k = ∑ j, c j * rectFive H j k := by
  constructor
  · rintro ⟨hs,hv⟩
    refine ⟨![x (0,0),x (0,1),x (0,2),x (2,2),x (1,2)],?_,?_⟩
    · rintro ⟨i,j⟩
      fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_succ,rectFive,hv,mul_comm] <;> exact hs _ _
    · intro c hc
      funext j
      have h (k : Fin 3 × Fin 3) := (hc k).symm
      fin_cases j
      · simpa [Fin.sum_univ_succ,rectFive] using h (0,0)
      · simpa [Fin.sum_univ_succ,rectFive] using h (0,1)
      · simpa [Fin.sum_univ_succ,rectFive] using h (0,2)
      · simpa [Fin.sum_univ_succ,rectFive] using h (2,2)
      · simpa [Fin.sum_univ_succ,rectFive] using h (1,2)
  · rintro ⟨c,hc,_⟩
    constructor
    · intro i j
      rw [hc (i,j),hc (j,i)]
      fin_cases i <;> fin_cases j <;> rfl
    · rw [hc (1,1),hc (1,2)]
      norm_num [Fin.sum_univ_succ,rectFive,mul_comm]

theorem rectFive_cost (H : ℤ) (h : 1 ≤ H) :
    (∏ j, ‖fun k => (rectFive H j k : ℝ)‖) = (H:ℝ) := by
  have hh : (1:ℝ) ≤ H := by exact_mod_cast h
  have hp : (0:ℝ) ≤ H := by linarith
  have eq (j : Fin 5) : ‖fun k => (rectFive H j k : ℝ)‖ = if j = 4 then (H:ℝ) else 1 := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (by split <;> positivity)).mpr
      rintro ⟨i,k⟩
      fin_cases i <;> fin_cases k <;> fin_cases j <;>
        norm_num [rectFive, Real.norm_eq_abs,abs_of_nonneg hp] <;> assumption
    · let p : Fin 5 → Fin 3 × Fin 3 := ![(0,0),(0,1),(0,2),(2,2),(1,1)]
      apply le_trans _ (norm_le_pi_norm (fun k => (rectFive H j k : ℝ)) (p j))
      fin_cases j <;> norm_num [p,rectFive,Real.norm_eq_abs,abs_of_nonneg hp]
  simp_rw [eq]
  simp

#print axioms rectFive_basis
#print axioms rectFive_cost
end Q484.Tensor
