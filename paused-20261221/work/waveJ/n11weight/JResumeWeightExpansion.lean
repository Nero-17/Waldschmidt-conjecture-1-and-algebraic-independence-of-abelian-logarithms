import Q484.OnePlaceFull.Joint
namespace Q484.OnePlaceFull
open Q484.Smooth
open scoped NumberField

theorem resumeWeightIntegralExpansion {F I : Type} [Field F] [NumberField F]
    (G : Ideal (𝓞 F)) (s : Finset I) (a : I → F) (m : I → ℤ)
    (ha : ∀ i ∈ s, IdealClears G (a i))
    (A R : ℝ) (hA : 0 ≤ A)
    (height : ∀ (σ : F →ₐ[ℚ] ℂ) i, i ∈ s → ‖σ (a i)‖ ≤ A)
    (grid : ∀ i ∈ s, ‖(m i : ℂ)‖ ≤ R) :
    IdealClears G (∑ i ∈ s, a i * (m i : F)) ∧
      ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (∑ i ∈ s, a i * (m i : F))‖ ≤ (s.card : ℝ) * (A * R) := by
  constructor
  · refine IdealClears.sum ?_
    intro i hi g hg
    obtain ⟨b, hb⟩ := ha i hi g hg
    refine ⟨b * (m i : 𝓞 F), ?_⟩
    rw [← mul_assoc, hb, map_mul, map_intCast]
  · intro σ
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ s, A * R := by
        refine Finset.sum_le_sum ?_
        intro i hi
        rw [map_mul, map_intCast, norm_mul]
        exact mul_le_mul (height σ i hi) (grid i hi) (norm_nonneg _) hA
      _ = _ := by simp

#print axioms resumeWeightIntegralExpansion
end Q484.OnePlaceFull
