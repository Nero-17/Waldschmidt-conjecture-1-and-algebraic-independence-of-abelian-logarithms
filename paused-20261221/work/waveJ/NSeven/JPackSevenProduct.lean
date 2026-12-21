import JPackSevenSlice
open MeasureTheory
namespace Q484.PackSeven
theorem product_decay {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (n : ℤ) (hn : n ≠ 0) (q : ℕ) (A B : ℝ) (F : Ω → ℕ → ℝ → ℂ) (χ : Ω → ℂ)
    (hχ : ∀ ω, ‖χ ω‖ = 1)
    (hF : ∀ ω, ∀ k < q, ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (F ω k) (F ω (k+1) x) x)
    (hc : ∀ ω, ∀ k ≤ q, ContinuousOn (F ω k) (Set.uIcc (0 : ℝ) 1))
    (hend : ∀ ω, ∀ k < q, F ω k 1 = F ω k 0)
    (htop : ∀ ω, ‖∫ x in (0 : ℝ)..1, F ω q x * phase n x‖ ≤ A * B^q)
    (hzero : ∀ ω, ‖∫ x in (0 : ℝ)..1, F ω 0 x * phase n x‖ ≤ A)
    (hi : Integrable (fun p : Ω × ℝ => (F p.1 0 p.2 * phase n p.2) * χ p.1)
       (ν.prod (volume.restrict (Set.Ioc (0 : ℝ) 1)))) :
    ‖∫ p : Ω × ℝ, (F p.1 0 p.2 * phase n p.2) * χ p.1
        ∂(ν.prod (volume.restrict (Set.Ioc (0 : ℝ) 1)))‖ ≤
      A * min 1 ((B/‖frequency n‖)^q) := by
  rw [integral_prod _ hi]
  have he (ω : Ω) :
      (∫ t in Set.Ioc (0 : ℝ) 1, (F ω 0 t * phase n t) * χ ω) =
      (∫ t in (0 : ℝ)..1, F ω 0 t * phase n t) * χ ω := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_mul_const]
  simp only [he]
  exact slice_decay ν n hn q A B F χ hχ hF hc hend htop hzero

end Q484.PackSeven

