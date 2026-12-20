import Q484.Local.Shear

namespace Q484.Local

variable {ι I : Type} [Fintype ι] [Fintype I]

/-- Both directions use one constant, chosen before the interpolation nodes. -/
theorem jetIncrement_uniform (Ω : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : ι → ℂ) (a : ℂ × (ι → ℂ) × (I → ι → ℂ)),
      ‖jetIncrement Ω z a‖ ≤ C * (1 + ‖z‖) * ‖a‖ ∧
      ‖(jetIncrement Ω z).symm a‖ ≤ C * (1 + ‖z‖) * ‖a‖ := by
  let P := (jetPeriod (I := I) Ω).toContinuousLinearEquiv
  let C := max ‖P.toContinuousLinearMap‖ ‖P.symm.toContinuousLinearMap‖
  refine ⟨C, (norm_nonneg _).trans (le_max_left _ _), ?_⟩
  intro z a
  have shear (b : ℂ × (ι → ℂ) × (I → ι → ℂ)) :
      ‖jetShear (R := ℂ) z b‖ ≤ (1 + ‖z‖) * ‖b‖ ∧
      ‖(jetShear (R := ℂ) z).symm b‖ ≤ (1 + ‖z‖) * ‖b‖ := by
    let d : ℂ × (ι → ℂ) × (I → ι → ℂ) := (0, b.1 • z, 0)
    have hd : ‖d‖ ≤ ‖b‖ * ‖z‖ := by
      have hx : ‖b.1‖ ≤ ‖b‖ := by
        rw [Prod.norm_def]
        exact le_max_left _ _
      change ‖((0 : ℂ), b.1 • z, (0 : I → ι → ℂ))‖ ≤ _
      rw [Prod.norm_def, Prod.norm_def, norm_zero, norm_zero,
        max_eq_left (norm_nonneg _), max_eq_right (norm_nonneg _), norm_smul]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg z)
    have hs : jetShear (R := ℂ) z b = b - d := by
      ext <;> simp [jetShear, d]
    have ht : (jetShear (R := ℂ) z).symm b = b + d := by
      ext <;> simp [jetShear, d]
    rw [hs, ht, show (1 + ‖z‖) * ‖b‖ = ‖b‖ + ‖b‖ * ‖z‖ by ring]
    exact ⟨(norm_sub_le _ _).trans (add_le_add le_rfl hd),
      (norm_add_le _ _).trans (add_le_add le_rfl hd)⟩
  constructor
  · change ‖P.symm.toContinuousLinearMap (jetShear z a)‖ ≤ _
    rw [mul_assoc]
    exact (P.symm.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul (le_max_right _ _) (shear a).1 (norm_nonneg _)
        ((norm_nonneg _).trans (le_max_left _ _)))
  · change ‖(jetShear (R := ℂ) z).symm (P.toContinuousLinearMap a)‖ ≤ _
    rw [mul_comm C, mul_assoc]
    exact (shear _).2.trans (mul_le_mul_of_nonneg_left
      ((P.toContinuousLinearMap.le_opNorm a).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg a))) (by positivity))

#print axioms jetIncrement_uniform
end Q484.Local
