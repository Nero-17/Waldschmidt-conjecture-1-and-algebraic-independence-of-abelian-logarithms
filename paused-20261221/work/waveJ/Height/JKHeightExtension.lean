import JHeightExtension

namespace Q484.HeightExtension
open Q484.AddChange

variable {K F G I : Type} [Field K] [NumberField K]
  [Field F] [NumberField F] [Field G] [NumberField G]
  [Algebra K F] [Algebra K G] [Fintype I]

private theorem normalizedHeight_at_pivot (x : I → F) (b : I) (hb : x b ≠ 0) :
    affineHeight ((x b)⁻¹ • x) = Height.logHeight x / Module.finrank ℚ F := by
  have h : ((x b)⁻¹ • x) b = 1 := inv_mul_cancel₀ hb
  rw [affineHeight_eq_of_one_coord _ b h]
  exact projectiveHeight_embedding (RingHom.id F) x b hb (x b)⁻¹ (inv_ne_zero hb)

theorem projectiveHeight_proportional
    (σ : F →ₐ[K] AlgebraicClosure K) (τ : G →ₐ[K] AlgebraicClosure K)
    (x : I → F) (y : I → G) (hx : x ≠ 0)
    (c : AlgebraicClosure K) (h : ∀ i, σ (x i) = c * τ (y i)) :
    Height.logHeight x / Module.finrank ℚ F =
      Height.logHeight y / Module.finrank ℚ G := by
  obtain ⟨b,hb⟩ : ∃ b, x b ≠ 0 := by
    by_contra! hz
    exact hx (funext hz)
  have hσ : σ (x b) ≠ 0 := (map_eq_zero_iff σ σ.injective).not.mpr hb
  rw [h b] at hσ
  have hc : c ≠ 0 := left_ne_zero_of_mul hσ
  have hy : y b ≠ 0 := by
    intro he
    exact hσ (by rw [he, map_zero, mul_zero])
  rw [← normalizedHeight_at_pivot x b hb, ← normalizedHeight_at_pivot y b hy]
  apply affineHeight_common_field σ τ
  intro i
  change σ ((x b)⁻¹ * x i) = τ ((y b)⁻¹ * y i)
  rw [map_mul, map_inv₀, h b, h i, map_mul, map_inv₀, mul_inv_rev,
    mul_assoc, ← mul_assoc c⁻¹ c, inv_mul_cancel₀ hc, one_mul]

end Q484.HeightExtension
