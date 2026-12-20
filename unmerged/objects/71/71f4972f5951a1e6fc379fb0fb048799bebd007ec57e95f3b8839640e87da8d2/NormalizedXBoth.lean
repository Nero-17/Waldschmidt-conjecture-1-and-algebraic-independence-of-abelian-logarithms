import Q484.HeightFull.ShortDerivative
import Q484.HeightFull.NormalizedXDescent
import Q484.HeightFull.NormalizedXUnique
namespace Q484.Height
open PowerSeries Filter Topology Q484.HeightDisk
set_option maxHeartbeats 900000
theorem normalizedX_complex {F : PowerSeries ℂ} {x y : ℂ → ℂ} (g₂ g₃ : ℂ)
    (hf : ShortSeries F (fun q => q^2 * x q))
    (hy : ∀ᶠ q in 𝓝[≠] (0 : ℂ), HasDerivAt x (y q) q)
    (he : ∀ᶠ q in 𝓝[≠] (0 : ℂ), y q ^ 2 = 4 * x q ^ 3 - g₂ * x q - g₃) :
    (X * derivative F - 2 * F)^2 = 4 * F^3 - C g₂ * X^4 * F - C g₃ * X^6 := by
  have b := short_BSeries hf hy
  have e := ((ShortSeries.const 4).mul ((hf.mul hf).mul hf)).sub
    (((ShortSeries.const g₂).mul (ShortSeries.X_pow 4)).mul hf)
  have h := (b.mul b).eq (e.sub ((ShortSeries.const g₃).mul (ShortSeries.X_pow 6))) (by
    filter_upwards [he] with q hq
    linear_combination q^6 * hq)
  have hb : C (-2) * ySeries F = X * derivative F - 2 * F := by
    have hu : (2 : PowerSeries ℂ) * C (2 : ℂ)⁻¹ = 1 := by
      simpa only [map_mul,map_ofNat,map_one] using congrArg (C : ℂ →+* PowerSeries ℂ)
        (mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0))
    rw [ySeries,map_neg,map_ofNat]
    linear_combination X * derivative F * hu
  rw [hb] at h
  simpa only [map_ofNat, pow_two, show F^3 = F * F * F by ring] using h

theorem normalizedX_both {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    (f : K →+* ℂ) (g : K →+* L) (g₂ g₃ : K)
    {F : PowerSeries ℂ} {x y : ℂ → ℂ} (A : PowerSeries L)
    (hF : constantCoeff F = 1) (ha : constantCoeff A = 1)
    (hf : ShortSeries F (fun q => q^2 * x q))
    (hy : ∀ᶠ q in 𝓝[≠] (0 : ℂ), HasDerivAt x (y q) q)
    (he : ∀ᶠ q in 𝓝[≠] (0 : ℂ), y q ^ 2 = 4 * x q ^ 3 - f g₂ * x q - f g₃)
    (hA : (X * derivative A - 2 * A)^2 =
        4 * A^3 - C (g g₂) * X^4 * A - C (g g₃) * X^6) :
    ∃ B : PowerSeries K, PowerSeries.map f B = F ∧ PowerSeries.map g B = A := by
  have hc := normalizedX_complex _ _ hf hy he
  obtain ⟨B,hB⟩ := normalizedX_descend f g₂ g₃ F hF hc
  refine ⟨B,hB,normalizedX_map g g₂ g₃ B A ?_ ha ?_ hA⟩
  · apply f.injective
    rw [← coeff_zero_eq_constantCoeff,← coeff_map,hB,coeff_zero_eq_constantCoeff,hF,map_one]
  · have hd : PowerSeries.map f (derivative B) = derivative F := by
      rw [← hB]
      ext n
      simp only [coeff_map,coeff_derivative,map_mul,map_add,map_one,map_natCast]
    ext n
    apply f.injective
    rw [← coeff_map,← coeff_map]
    simpa only [map_pow,map_sub,map_mul,map_ofNat,map_X,map_C,hd,hB] using congrArg (coeff n) hc
#print axioms normalizedX_both
end Q484.Height
