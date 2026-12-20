import Q484.HeightDisk.LongPointPreimage
import Q484.HeightDisk.LargeXNorm
import Q484.HeightDisk.LargeXSmallT

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

theorem longPointRange (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) (W T : PowerSeries K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (x y : K) :
    (y^2 + E.a₁*x*y + E.a₃*y = x^3 + E.a₂*x^2 + E.a₄*x + E.a₆ ∧
      (p:ℝ)^12 ≤ ‖x‖) ↔
    ∃! q : K, ‖q‖ ≤ ((p:ℝ)^6)⁻¹ ∧ q ≠ 0 ∧
      longPointX E W T q = x ∧ longPointY E W T q = y := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  constructor
  · rintro ⟨he,hx⟩
    have hn := largeXNorm E x y h1 h2 h3 h4 h6 he ((one_lt_pow₀ hp1 (by decide)).trans_le hx)
    obtain ⟨hy,hs,ht⟩ := largeXSmallT x y hp1 hn hx
    exact longPointPreimage p E W T h1 h2 h3 h4 h6 hw hflow x y he hy hs ht
  · rintro ⟨q,⟨hq,hne,rfl,rfl⟩,_⟩
    obtain ⟨he,hx,_⟩ := longPoint p E W T h1 h2 h3 h4 h6 hw hflow q hq hne
    refine ⟨he,?_⟩
    have hq0 := norm_pos_iff.mpr hne
    rw [hx,← inv_inv ((p:ℝ)^12),inv_le_inv₀ (by positivity) (by positivity),
      show (p:ℝ)^12 = ((p:ℝ)^6)^2 by ring,← inv_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hq _

#print axioms longPointRange
end Q484.HeightDisk
