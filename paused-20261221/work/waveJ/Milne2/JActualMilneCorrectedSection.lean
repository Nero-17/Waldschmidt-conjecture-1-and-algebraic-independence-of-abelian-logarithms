import JActualMilneChartMean
open scoped TensorProduct
namespace Q484.PositiveSection

theorem milneCorrectedSection {F B I J : Type} [Field F] [Algebra F ℂ]
    [CommRing B] [Algebra F B] [Fintype I] [Fintype J]
    (coord : I → B) (M : ℕ) (b : J → B) (c : J → ℂ)
    (f cut v : (B →ₐ[F] ℂ) → ℂ) (η : ℝ)
    (hcut : ∀ φ, 2 * η ≤ ‖frame coord φ‖ → cut φ = 1)
    (hsection : ∀ φ : B →ₐ[F] ℂ,
      (∑ j, c j * φ (b j)) * frame coord φ ^ M =
        cut φ * f φ * frame coord φ ^ M - v φ) (hη : 0 ≤ η) :
    ∃ a : B ⊗[F] ℂ,
      (∀ φ, chartEval φ a * frame coord φ ^ M =
        cut φ * f φ * frame coord φ ^ M - v φ) ∧
      ∀ φ, 4 * η ≤ ‖frame coord φ‖ →
        (f φ - chartEval φ a) * frame coord φ ^ M = v φ := by
  have hh : ∀ φ : B →ₐ[F] ℂ,
      chartEval φ (∑ j, b j ⊗ₜ[F] c j) * frame coord φ ^ M =
        cut φ * f φ * frame coord φ ^ M - v φ := by
    intro φ
    rw [← hsection φ,map_sum]
    simp [chartEval,mul_comm]
  refine ⟨_,hh,?_⟩
  intro φ hφ
  rw [sub_mul,hh φ,hcut φ (by linarith),one_mul,sub_sub_cancel]

end Q484.PositiveSection
