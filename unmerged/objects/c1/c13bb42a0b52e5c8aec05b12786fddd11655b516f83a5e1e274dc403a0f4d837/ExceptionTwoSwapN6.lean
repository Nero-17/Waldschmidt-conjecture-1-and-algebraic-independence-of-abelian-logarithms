import Q484.JointCrystal.CMReferenceFrame

namespace Q484.Crystal

theorem exceptionTwoSwapN6 {K : Type} [Field K] {z u : K} (hzu : z ≠ u)
    (J : Matrix (Fin 2) (Fin 2) K)
    (swap : J * !![z,0;0,u] = !![u,0;0,z] * J) (sq : J * J = -1) :
    ∃ c : K, c ≠ 0 ∧ J = !![0,c;-c⁻¹,0] := by
  have h₀ := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 0) swap
  have h₁ := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 1 1) swap
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h₀ h₁
  have d₀ : J 0 0 = 0 := by
    by_contra hn
    exact hzu (mul_left_cancel₀ hn (h₀.trans (mul_comm _ _)))
  have d₁ : J 1 1 = 0 := by
    by_contra hn
    exact hzu.symm (mul_left_cancel₀ hn (h₁.trans (mul_comm _ _)))
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 0) sq
  simp [Matrix.mul_apply, Fin.sum_univ_two, d₀] at h
  have hc : J 0 1 ≠ 0 := by
    intro hz
    simp [hz] at h
  have he : J 1 0 = -(J 0 1)⁻¹ := by
    apply mul_left_cancel₀ hc
    rw [h,mul_neg,mul_inv_cancel₀ hc]
  refine ⟨J 0 1,hc,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [d₀,d₁,he]

#print axioms exceptionTwoSwapN6
end Q484.Crystal
