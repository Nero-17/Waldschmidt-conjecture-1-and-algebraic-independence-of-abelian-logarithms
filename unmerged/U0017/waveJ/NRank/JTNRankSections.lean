import JQNRankSections
import JPNRankSections

open scoped TensorProduct
namespace Q484.PositiveSection

/-- Split before weighting. A single list of terms then works for every
power of the frame, including at points where the frame vanishes. -/
theorem regularChartAllPowers {F B I : Type} [Field F] [Algebra F ℂ]
    [CommRing B] [Algebra F B] [Fintype I] (z : I → B) (p : MvPolynomial I ℂ) :
    ∃ (J : Type) (_ : Fintype J) (t : J → B × ℂ), ∀ (M : ℕ) (x : B →ₐ[F] ℂ),
      ∑ j, chartEval x ((t j).1 ⊗ₜ[F] (t j).2) * frame z x ^ M =
        MvPolynomial.eval (fun i => x (z i)) p * frame z x ^ M := by
  obtain ⟨J,hJ,t,h⟩ := weightedPureExpansion (F := F) z 0 _
    (regularChartWeightedImage (F := F) z 0 p)
  letI : Fintype J := hJ
  refine ⟨J,hJ,t,?_⟩
  intro M x
  have hx := h x
  simp only [pow_zero, mul_one] at hx
  rw [← Finset.sum_mul, hx]

/-- The algebraic witness and the uniform bound required by
cutoff_uniform_bounds, from a regular representative of the corrected section. -/
theorem correctedSectionOfRegularChart {F B I : Type} [Field F] [Algebra F ℂ]
    [CommRing B] [Algebra F B] [Fintype I] (z : I → B)
    (f cut v : (B →ₐ[F] ℂ) → ℂ) (M g : ℕ) (C U V : ℝ)
    (p : MvPolynomial I ℂ)
    (localValue : ∀ x : B →ₐ[F] ℂ, MvPolynomial.eval (fun i => x (z i)) p *
      frame z x ^ M = cut x * f x * frame z x ^ M - v x)
    (bound : ∀ x, ‖cut x * f x * frame z x ^ M - v x‖ ≤ C * (M : ℝ) ^ g * (U + V)) :
    ∃ s : B ⊗[F] ℂ, (∀ x, chartEval x s * frame z x ^ M =
      cut x * f x * frame z x ^ M - v x) ∧
      ∀ x, ‖chartEval x s * frame z x ^ M‖ ≤ C * (M : ℝ) ^ g * (U + V) := by
  obtain ⟨J,hJ,t,h⟩ := regularChartAllPowers (F := F) z p
  letI : Fintype J := hJ
  exact correctedSectionOfExpansion z f cut v M g C U V Finset.univ
    (fun j : J => (t j).1 ⊗ₜ[F] (t j).2) (fun x => (h M x).trans (localValue x)) bound

end Q484.PositiveSection
