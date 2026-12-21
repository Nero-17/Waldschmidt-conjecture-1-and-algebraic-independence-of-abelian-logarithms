import Q484.HeightDisk.LongX
import Q484.HeightDisk.YSeries
import Q484.HeightDisk.SigmaLog
import Q484.HeightDisk.SigmaExp

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
noncomputable section
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K]

def sSeries (F : PowerSeries K) := F * (ySeries F)⁻¹
def sigmaSeries (F : PowerSeries K) := hExpSeries (sigmaLog F)
def scalarSeries (F : PowerSeries K) := sSeries F * (sigmaSeries F)⁻¹

set_option maxHeartbeats 1300000

theorem longUnits (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (A T : PowerSeries K) (a₁ b₂ : K)
    (hA : constantCoeff A = 1) (ha : ∀ n, ‖coeff n A‖ ≤ 1)
    (ht : UnitBound (p:ℝ) T) (ha₁ : coeff 1 A = -a₁)
    (ht₁ : coeff 1 T = -a₁ / 2) (hb₂ : ‖b₂‖ ≤ 1) :
    let F := longX A T b₂
    UnitBound (p:ℝ) F ∧ coeff 1 F = 0 ∧
    UnitBound ((p:ℝ)^2) (ySeries F) ∧ UnitBound ((p:ℝ)^2) (sSeries F) ∧
    (∀ n, ‖coeff n (sigmaLog F)‖ ≤ ((p:ℝ)^2)^n) ∧
    UnitBound ((p:ℝ)^3) (sigmaSeries F) ∧ UnitBound ((p:ℝ)^3) (scalarSeries F) := by
  let F := longX A T b₂
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_lt.le
  have hp2 : 1 ≤ (p:ℝ)^2 := one_le_pow₀ hp1
  have hp3 : 1 ≤ (p:ℝ)^3 := one_le_pow₀ hp1
  obtain ⟨hx,h1⟩ := longX_bound A T b₂ (p:ℝ) hp1 hA ha ht
    (by rw [ha₁,ht₁]; ring) (norm_b₂_div_twelve p b₂ hb₂)
  have h0 : coeff 0 F = 1 := by rw [coeff_zero_eq_constantCoeff]; exact hx.1
  have hy : UnitBound ((p:ℝ)^2) (ySeries F) := by
    refine ⟨?_,ySeries_bound p F hx.2⟩
    rw [← coeff_zero_eq_constantCoeff]
    exact ySeries_zero F h0
  have hs : UnitBound ((p:ℝ)^2) (sSeries F) :=
    (hx.mono hp1 (le_self_pow₀ hp1 (by decide : (2:ℕ) ≠ 0))).mul (hy.inv hp2) hp2
  have hl := sigmaLog_bound p F hx.2
  have he : UnitBound ((p:ℝ)^3) (sigmaSeries F) := by
    rw [show (p:ℝ)^3=(p:ℝ)^2*p by ring]
    exact sigmaExp_bound p (sigmaLog F) ((p:ℝ)^2) hp2 (sigmaLog_constantCoeff F) hl
  exact ⟨hx,h1,hy,hs,hl,he,
    (hs.mono hp2 (pow_le_pow_right₀ hp1 (by decide : 2 ≤ 3))).mul (he.inv hp3) hp3⟩

#print axioms longUnits
end
end Q484.HeightDisk
