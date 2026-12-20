import Q484.HeightDisk.PointGroup
import Q484.HeightDisk.LongPointRange

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid WeierstrassCurve.Affine
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option maxHeartbeats 1200000

theorem groupRange (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) [E.IsElliptic] (W T : PowerSeries K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (P : E.toAffine.Point) :
    (∃ q : K, ‖q‖ ≤ ((p:ℝ)^6)⁻¹ ∧ longGroupPoint E W T q = P) ↔
    P = 0 ∨ ∃ (x y : K) (h : E.toAffine.Nonsingular x y),
      P = .some x y h ∧ (p:ℝ)^12 ≤ ‖x‖ := by
  constructor
  · rintro ⟨q,hq,rfl⟩
    by_cases hn : q = 0
    · exact Or.inl (by rw [hn,longGroupPoint_zero])
    have h := longPoint p E W T h1 h2 h3 h4 h6 hw hflow q hq hn
    have eq : E.toAffine.Equation (longPointX E W T q) (longPointY E W T q) := by
      rw [equation_iff]
      linear_combination h.1
    refine Or.inr ⟨_,_,equation_iff_nonsingular.mp eq,longGroupPoint_some E W T q hn eq,?_⟩
    have hq0 := norm_pos_iff.mpr hn
    have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
    rw [h.2.1,← inv_inv ((p:ℝ)^12),inv_le_inv₀ (by positivity) (by positivity),
      show (p:ℝ)^12 = ((p:ℝ)^6)^2 by ring,← inv_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hq _
  · rintro (rfl|⟨x,y,h,rfl,hx⟩)
    · exact ⟨0,by rw [norm_zero]; positivity,longGroupPoint_zero E W T⟩
    have eq := equation_iff_nonsingular.mpr h
    rw [equation_iff] at eq
    have he : y^2 + E.a₁*x*y + E.a₃*y = x^3 + E.a₂*x^2 + E.a₄*x + E.a₆ := by
      linear_combination eq
    obtain ⟨q,⟨hq,hn,rfl,rfl⟩,_⟩ :=
      (longPointRange p E W T h1 h2 h3 h4 h6 hw hflow x y).mp ⟨he,hx⟩
    exact ⟨q,hq,longGroupPoint_some E W T q hn (equation_iff_nonsingular.mpr h)⟩

#print axioms groupRange
end Q484.HeightDisk
