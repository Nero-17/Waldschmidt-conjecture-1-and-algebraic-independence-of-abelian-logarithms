import Q484.HeightComplex.FactorModeStopped

namespace Q484.Height.ComplexFactor
open scoped Matrix
noncomputable section
set_option maxHeartbeats 1600000
variable {d : ℕ} {I : Type} {K : I → Type}
  (e : AnalyticIndex K ≃ Fin d) (Ω : Matrix (Fin 2) (Fin 2) ℂ)
  (b : I → Fin 2 → ℂ) (γ χ q : ∀ i, K i → ℂ) (s : Fin d → Bool)

def samplingCorrection : Matrix (Fin d) (Fin d) ℂ :=
  LinearMap.toMatrix' (LinearMap.pi (fun k => shearRow e (-χ) (-q) (e.symm k) -
    (match e.symm k with
    | some (.inl (i,t)) => b i t
    | some (.inr ⟨i,j⟩) => γ i j
    | _ => 0) • LinearMap.proj (e none)))

theorem samplingCorrection_apply (x : Fin d → ℂ) :
    samplingCorrection e b γ χ q *ᵥ
      (algebraicMatrix e χ q (analyticMatrix e Ω b γ) s *ᵥ x) =
    algebraicMatrix e 0 0 (analyticMatrix e Ω 0 0) s *ᵥ x := by
  funext k
  obtain ⟨a,rfl⟩ := e.surjective k
  rw [samplingCorrection, LinearMap.toMatrix'_mulVec, algebraic_apply]
  simp only [LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, e.symm_apply_apply, smul_eq_mul]
  rcases a with _ | (⟨i,t⟩ | ⟨i,j⟩)
  · simp [shearRow, algebraic_apply, analytic_apply, periodRow]
  · simp [shearRow, logIndex, algebraic_apply, analytic_apply, periodRow] <;> ring
  · simp [shearRow, centerIndex, logIndex, algebraic_apply, analytic_apply, periodRow]
    <;> ring

theorem samplingIncrement (hΩ : IsUnit Ω.det) :
    modeTau • (algebraicMatrix e χ q (analyticMatrix e Ω b γ) s)⁻¹ =
    (modeTau • (algebraicMatrix e 0 0 (analyticMatrix e Ω 0 0) s)⁻¹) *
      samplingCorrection e b γ χ q := by
  have h := algebraic_unit e χ q (analyticMatrix e Ω b γ) s
    (analytic_unit e Ω b γ hΩ)
  have h₀ := algebraic_unit e 0 0 (analyticMatrix e Ω 0 0) s
    (analytic_unit e Ω 0 0 hΩ)
  have eq : samplingCorrection e b γ χ q * algebraicMatrix e χ q (analyticMatrix e Ω b γ) s =
      algebraicMatrix e 0 0 (analyticMatrix e Ω 0 0) s := by
    ext i j
    have he := congrFun (samplingCorrection_apply e Ω b γ χ q s
      (fun k => (1 : Matrix (Fin d) (Fin d) ℂ) k j)) i
    rw [Matrix.mulVec_mulVec] at he
    simpa [Matrix.mulVec, dotProduct, Matrix.one_apply] using he
  have hc := congrArg (fun A => A * (algebraicMatrix e χ q (analyticMatrix e Ω b γ) s)⁻¹) eq
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h, Matrix.mul_one] at hc
  rw [hc, ← Matrix.mul_assoc, Matrix.smul_mul, Matrix.nonsing_inv_mul _ h₀,
    Matrix.smul_mul, Matrix.one_mul]

end
end Q484.Height.ComplexFactor

