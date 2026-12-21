import JLNRankSections

open scoped TensorProduct
namespace Q484.PositiveSection

theorem correctedSectionOfChartBasis {F B I S J : Type} [Field F] [Algebra F ℂ]
    [CommRing B] [Algebra F B] [Fintype I] [AddCommGroup S] [Module ℂ S]
    [Fintype J] (basis : Module.Basis J ℂ S)
    (a : J → B ⊗[F] ℂ) (sectionValue : S)
    (z : I → B) (f cut v : (B →ₐ[F] ℂ) → ℂ) (M g : ℕ) (C U V : ℝ)
    (localValue : ∀ x, (basis.constr ℂ (fun j => chartEval x (a j) * frame z x ^ M)) sectionValue =
      cut x * f x * frame z x ^ M - v x)
    (bound : ∀ x, ‖cut x * f x * frame z x ^ M - v x‖ ≤ C * (M : ℝ) ^ g * (U + V)) :
    ∃ s : B ⊗[F] ℂ, (∀ x, chartEval x s * frame z x ^ M =
      cut x * f x * frame z x ^ M - v x) ∧
      ∀ x, ‖chartEval x s * frame z x ^ M‖ ≤ C * (M : ℝ) ^ g * (U + V) := by
  classical
  refine correctedSectionOfFiniteBasis basis (fun j c => ((1 : B) ⊗ₜ[F] c) * a j)
    sectionValue z f cut v M g C U V
    (fun x => basis.constr ℂ (fun j => chartEval x (a j) * frame z x ^ M)) ?_ localValue bound
  intro x j c
  have hc : chartEval x ((1 : B) ⊗ₜ[F] c) = c := by
    change x 1 * c = c
    rw [map_one, one_mul]
  rw [map_mul, hc, mul_assoc, Module.Basis.constr_basis, smul_eq_mul]

end Q484.PositiveSection
