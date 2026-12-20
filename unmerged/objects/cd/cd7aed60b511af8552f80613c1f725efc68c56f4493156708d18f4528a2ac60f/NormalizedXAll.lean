import Q484.HeightFull.NormalizedXBoth
import Q484.HeightDisk.LongEquation

namespace Q484.Height
open PowerSeries Filter Topology Q484.HeightDisk
set_option maxHeartbeats 1000000

theorem normalizedX_all {K : Type} [Field K] [CharZero K]
    (f : K →+* ℂ) (g₂ g₃ : K)
    {F : PowerSeries ℂ} {x y : ℂ → ℂ}
    (hF : constantCoeff F = 1)
    (hf : ShortSeries F (fun q => q^2 * x q))
    (hy : ∀ᶠ q in 𝓝[≠] (0 : ℂ), HasDerivAt x (y q) q)
    (he : ∀ᶠ q in 𝓝[≠] (0 : ℂ), y q ^ 2 = 4 * x q ^ 3 - f g₂ * x q - f g₃) :
    ∃ B : PowerSeries K, PowerSeries.map f B = F ∧
      ∀ (L : Type) [NormedField L] [CharZero L] (g : K →+* L)
        (E : WeierstrassCurve L) (W T : PowerSeries L),
        LongWEquation E W →
        derivative (X*T) = PowerSeries.subst (X*T) (longField E W) →
        g g₂ = E.c₄/12 → g g₃ = E.c₆/216 →
        PowerSeries.map g B = longX W⁻¹ T E.b₂ := by
  obtain ⟨B,hB⟩ := normalizedX_descend f g₂ g₃ F hF (normalizedX_complex _ _ hf hy he)
  refine ⟨B,hB,?_⟩
  intro L _ _ g E W T hw hflow hg₂ hg₃
  obtain ⟨ha,hA⟩ := longX_equation E W T hw hflow
  rw [← hg₂,← hg₃] at hA
  obtain ⟨D,hD,hd⟩ := normalizedX_both f g g₂ g₃ _ hF ha hf hy he hA
  have eq : B = D := by
    ext n
    apply f.injective
    rw [← coeff_map,← coeff_map,hB,hD]
  rw [eq,hd]

#print axioms normalizedX_all
end Q484.Height
