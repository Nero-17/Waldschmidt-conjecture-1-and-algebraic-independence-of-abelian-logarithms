import Q484.HeightDisk.LongPoint
import Q484.HeightDisk.FlowOnto
import Q484.HeightDisk.AffineUnique
import Q484.HeightDisk.ChartNonzero

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option maxHeartbeats 1500000

theorem longPointPreimage (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) (W T : PowerSeries K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (x y : K) (he : y^2 + E.a₁*x*y + E.a₃*y = x^3 + E.a₂*x^2 + E.a₄*x + E.a₆)
    (hy : y ≠ 0) (hsmall : ‖-1/y‖ < 1) (ht : ‖-x/y‖ ≤ ((p:ℝ)^6)⁻¹) :
    ∃! q : K, ‖q‖ ≤ ((p:ℝ)^6)⁻¹ ∧ q ≠ 0 ∧
      longPointX E W T q = x ∧ longPointY E W T q = y := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hr : ((p:ℝ)^6)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp1 (by decide))
  have hu := (modelCoefficients p E W T h1 h2 h3 h4 h6 hw hflow).2.2.1
  obtain ⟨q,⟨hq,hval⟩,huniq⟩ := flowOnto hp1 hu ht
  have hne : q ≠ 0 := by
    intro hz
    apply chartNonzero E x y h3 h6 he hsmall hy
    rw [← hval,hz,zero_mul]
  obtain ⟨hc,_,_,hn,htq,hs⟩ := longPoint p E W T h1 h2 h3 h4 h6 hw hflow q hq hne
  have hs' := hs.trans_lt (pow_lt_one₀ (norm_nonneg q) (hq.trans_lt hr) (by decide))
  have eq := affineUnique E (-x/y) _ _ x y h1 h2 h3 h4 h6 hc he
    (hval.symm.trans htq) rfl (ht.trans_lt hr) hs' hsmall hn hy
  refine ⟨q,⟨hq,hne,eq⟩,?_⟩
  rintro r ⟨hr',hrn,hx,hy'⟩
  refine huniq r ⟨hr',?_⟩
  have hv := (longPoint p E W T h1 h2 h3 h4 h6 hw hflow r hr' hrn).2.2.2.2.1
  rw [hv,hx,hy']

#print axioms longPointPreimage
end Q484.HeightDisk
