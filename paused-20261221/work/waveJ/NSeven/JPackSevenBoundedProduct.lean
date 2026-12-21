import JPackSevenProduct
open MeasureTheory
namespace Q484.PackSeven

theorem phase_interval_bound (F : ℝ → ℂ) (n : ℤ) (A : ℝ)
    (hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1, ‖F x‖ ≤ A) :
    ‖∫ x in (0 : ℝ)..1, F x * phase n x‖ ≤ A := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hi : Integrable (fun _ : ℝ => A) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    integrable_const _
  have hb : ∀ᵐ x ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), ‖F x * phase n x‖ ≤ A := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [norm_mul, phase_unit, mul_one]
    exact hF x (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨hx.1.le, hx.2⟩)
  simpa using norm_integral_le_of_norm_le hi hb

theorem bounded_product_decay {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] [SecondCountableTopology Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (n : ℤ) (hn : n ≠ 0) (q : ℕ) (A B : ℝ) (F : Ω → ℕ → ℝ → ℂ) (χ : Ω → ℂ)
    (hχ : ∀ ω, ‖χ ω‖ = 1) (hχc : Continuous χ)
    (hF : ∀ ω, ∀ k < q, ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (F ω k) (F ω (k+1) x) x)
    (hc : ∀ ω, ∀ k ≤ q, ContinuousOn (F ω k) (Set.uIcc (0 : ℝ) 1))
    (hend : ∀ ω, ∀ k < q, F ω k 1 = F ω k 0)
    (hjoint : Continuous (fun p : Ω × ℝ => F p.1 0 p.2))
    (htop : ∀ ω, ∀ t ∈ Set.uIcc (0 : ℝ) 1, ‖F ω q t‖ ≤ A * B^q)
    (hzero : ∀ ω, ∀ t ∈ Set.uIcc (0 : ℝ) 1, ‖F ω 0 t‖ ≤ A) :
    ‖∫ p : Ω × ℝ, (F p.1 0 p.2 * phase n p.2) * χ p.1
        ∂(ν.prod (volume.restrict (Set.Ioc (0 : ℝ) 1)))‖ ≤
      A * min 1 ((B/‖frequency n‖)^q) := by
  refine product_decay ν n hn q A B F χ hχ hF hc hend
    (fun ω => phase_interval_bound _ n _ (htop ω))
    (fun ω => phase_interval_bound _ n _ (hzero ω)) ?_
  have hp : Continuous (phase n) :=
    continuous_iff_continuousAt.mpr (fun t => (phase_deriv n t).continuousAt)
  have hcont : Continuous (fun p : Ω × ℝ =>
      (F p.1 0 p.2 * phase n p.2) * χ p.1) :=
    (hjoint.mul (hp.comp continuous_snd)).mul (hχc.comp continuous_fst)
  have hm : ∀ᵐ p ∂(ν.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))),
      p.2 ∈ Set.Ioc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  apply (integrable_const A).mono' hcont.aestronglyMeasurable
  filter_upwards [hm] with p hp'
  rw [norm_mul, norm_mul, phase_unit, hχ, mul_one, mul_one]
  exact hzero p.1 p.2 (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨hp'.1.le, hp'.2⟩)

end Q484.PackSeven
