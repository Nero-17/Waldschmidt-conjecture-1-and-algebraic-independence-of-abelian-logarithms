import JResumeWeightExpansion
namespace Q484.OnePlaceFull
open Q484.Smooth
open scoped NumberField

theorem towerNextReciprocal {F : Type} [Field F] [NumberField F]
    {d M : ℕ} (hd : d ≠ 0) (hm : d ∣ M) :
    IdealClears (Ideal.span ({(M : 𝓞 F)} : Set (𝓞 F))) ((d : F)⁻¹) := by
  obtain ⟨n, rfl⟩ := hm
  intro a ha
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp ha
  refine ⟨(n : 𝓞 F) * c, ?_⟩
  rw [hc]
  simp only [map_mul, map_natCast, Nat.cast_mul]
  have hn : (d : F) ≠ 0 := by exact_mod_cast hd
  calc
    _ = ((n : F) * algebraMap (𝓞 F) F c) * ((d : F) * (d : F)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hn, mul_one]

theorem towerNextDivided {F : Type} [Field F] [NumberField F]
    {G : Ideal (𝓞 F)} {y : F} {W : ℝ} {d M : ℕ}
    (hd : d ≠ 0) (hm : d ∣ M)
    (hy : IdealClears G y ∧ ∀ σ : F →ₐ[ℚ] ℂ, ‖σ y‖ ≤ W) :
    IdealClears (G * Ideal.span ({(M : 𝓞 F)} : Set (𝓞 F))) (y / (d : F)) ∧
      ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (y / (d : F))‖ ≤ W := by
  constructor
  · rw [div_eq_mul_inv]
    exact IdealClears.mul hy.1 (towerNextReciprocal hd hm)
  · intro σ
    rw [map_div₀, map_natCast, norm_div, Complex.norm_natCast]
    have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
    exact (div_le_self (norm_nonneg _) hd').trans (hy.2 σ)

#print axioms towerNextDivided
end Q484.OnePlaceFull
