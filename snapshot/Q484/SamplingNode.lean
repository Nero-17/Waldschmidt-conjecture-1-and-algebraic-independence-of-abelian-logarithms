import Q484.SamplingIncrement

namespace Q484.Height.ComplexFactor
open scoped Matrix
noncomputable section
variable {d : ℕ} {I : Type} {K : I → Type}

theorem samplingNode (e : AnalyticIndex K ≃ Fin d) (Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (l : I → Fin 2 → ℂ) (g χ q : ∀ i, K i → ℂ) (n₀ : ℕ)
    (hΩ : IsUnit Ω.det) (θ ξ : Fin d → ℂ) :
    let b := fun i t => (n₀ : ℂ) * l i t
    let γ := fun i j => (n₀ : ℂ) * g i j
    let M := algebraicMatrix e χ q (analyticMatrix e Ω b γ) (fun _ => false)
    let P := algebraicMatrix e 0 0 (analyticMatrix e Ω 0 0) (fun _ => false)
    P *ᵥ (θ + M⁻¹ *ᵥ ξ) = P *ᵥ θ + samplingCorrection e b γ χ q *ᵥ ξ := by
  intro b γ M P
  have hM : IsUnit M.det := algebraic_unit _ _ _ _ _ (analytic_unit _ _ _ _ hΩ)
  have h := samplingCorrection_apply e Ω b γ χ q (fun _ => false) (M⁻¹ *ᵥ ξ)
  change samplingCorrection e b γ χ q *ᵥ (M *ᵥ (M⁻¹ *ᵥ ξ)) = P *ᵥ (M⁻¹ *ᵥ ξ) at h
  have cancel : M *ᵥ (M⁻¹ *ᵥ ξ) = ξ := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec]
  rw [cancel] at h
  rw [Matrix.mulVec_add, h]

end
end Q484.Height.ComplexFactor

