import Q484.Smooth.Ideal
namespace Q484.TraceFull
open NumberField Q484.Smooth
open scoped NumberField
variable {F : Type} [Field F] [NumberField F]

theorem word1450_fraction (D : Ideal (𝓞 F)) (x : F) (b c : 𝓞 F)
    (hc : algebraMap (𝓞 F) F c ≠ 0)
    (hd : D ≤ Ideal.span {c})
    (hx : algebraMap (𝓞 F) F c * x = algebraMap (𝓞 F) F b)
    (h : ℝ) (hb : ∀ σ : F →ₐ[ℚ] ℂ,
      ‖σ (algebraMap (𝓞 F) F b)‖ ≤ ‖σ (algebraMap (𝓞 F) F c)‖ * (2 : ℝ) ^ h) :
    IdealClears D x ∧ ∀ σ : F →ₐ[ℚ] ℂ, ‖σ x‖ ≤ (2 : ℝ) ^ h := by
  constructor
  · intro z hz
    obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp (hd hz)
    refine ⟨r * b, ?_⟩
    rw [hr, mul_comm c r, map_mul, mul_assoc, hx, map_mul]
  · intro σ
    have hpos : 0 < ‖σ (algebraMap (𝓞 F) F c)‖ :=
      norm_pos_iff.mpr (fun he => hc (σ.injective (he.trans (map_zero σ).symm)))
    apply le_of_mul_le_mul_left _ hpos
    rw [← norm_mul, ← map_mul, hx]
    exact hb σ
end Q484.TraceFull
