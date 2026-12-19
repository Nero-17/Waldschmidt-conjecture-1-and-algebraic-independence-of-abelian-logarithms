import Q484.HeightDisk.LongUnits
import Q484.HeightDisk.SmallUnit
import Q484.HeightDisk.HKernel

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option maxHeartbeats 1600000

def DiskUnit (p : ℝ) (S : PowerSeries K) : Prop :=
  ∀ q : K, ‖q‖ ≤ (p^6)⁻¹ →
    ∃ u : K, HasSum (fun n : ℕ => coeff n S * q^n) u ∧ ‖u‖ = 1

theorem UnitBound.disk {p : ℝ} {S : PowerSeries K} {j : ℕ}
    (h : UnitBound (p^j) S) (hp : 2 ≤ p) (hj : j ≤ 5) :
    DiskUnit p S ∧ DiskUnit p S⁻¹ := by
  have hp1 : 1 ≤ p := by linarith
  have hu := h.mono (one_le_pow₀ hp1) (pow_le_pow_right₀ hp1 hj)
  have hi := hu.inv (one_le_pow₀ hp1)
  constructor
  · intro q hq
    exact smallUnit_hasSum hp S (by rw [coeff_zero_eq_constantCoeff]; exact hu.1) hu.2 hq
  · intro q hq
    exact smallUnit_hasSum hp S⁻¹ (by rw [coeff_zero_eq_constantCoeff]; exact hi.1) hi.2 hq

theorem longDisk (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (A T : PowerSeries K) (a₁ b₂ : K)
    (hA : constantCoeff A = 1) (ha : ∀ n, ‖coeff n A‖ ≤ 1)
    (ht : UnitBound (p:ℝ) T) (ha₁ : coeff 1 A = -a₁)
    (ht₁ : coeff 1 T = -a₁ / 2) (hb₂ : ‖b₂‖ ≤ 1) :
    let F := longX A T b₂
    (DiskUnit (p:ℝ) F ∧ DiskUnit (p:ℝ) F⁻¹) ∧
    (DiskUnit (p:ℝ) (ySeries F) ∧ DiskUnit (p:ℝ) (ySeries F)⁻¹) ∧
    (DiskUnit (p:ℝ) (sSeries F) ∧ DiskUnit (p:ℝ) (sSeries F)⁻¹) ∧
    (DiskUnit (p:ℝ) (sigmaSeries F) ∧ DiskUnit (p:ℝ) (sigmaSeries F)⁻¹) ∧
    (DiskUnit (p:ℝ) (scalarSeries F) ∧ DiskUnit (p:ℝ) (scalarSeries F)⁻¹) ∧
    (∀ q : K, ‖q‖ ≤ ((p:ℝ)^6)⁻¹ →
      ∃ u : K, HasSum (fun n : ℕ => coeff n (sigmaLog F) * q^n) u ∧ ‖u‖ ≤ 1) ∧
    (∀ (x : ℕ → K) (b : K), (∀ n, ‖x n‖ ≤ ((p:ℝ)^3)^(n+1)) → ‖b‖ ≤ (p:ℝ)^3 →
      DiskUnit (p:ℝ) (scalarSeries F * hExpSeries (hJetKernel x b)) ∧
      DiskUnit (p:ℝ) (scalarSeries F * hExpSeries (hJetKernel x b))⁻¹) := by
  obtain ⟨hx,_,hy,hs,hl,he,hc⟩ := longUnits p A T a₁ b₂ hA ha ht ha₁ ht₁ hb₂
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.out.two_le
  have hp1 : 1 ≤ (p:ℝ) := by linarith
  have hx' : UnitBound ((p:ℝ)^1) (longX A T b₂) := by simpa using hx
  refine ⟨hx'.disk hp2 (by decide), hy.disk hp2 (by decide), hs.disk hp2 (by decide),
    he.disk hp2 (by decide), hc.disk hp2 (by decide), ?_, ?_⟩
  · intro q hq
    refine smallLog_hasSum hp2 _ ?_ ?_ hq
    · rw [coeff_zero_eq_constantCoeff,sigmaLog_constantCoeff]
    · intro n
      exact (hl n).trans (pow_le_pow_left₀ (by positivity)
        (pow_le_pow_right₀ hp1 (by decide : 2 ≤ 5)) n)
  · intro x b hxb hb
    exact (kernel_unit p x b _ hxb hb hc).disk hp2 le_rfl

#print axioms longDisk
end Q484.HeightDisk
