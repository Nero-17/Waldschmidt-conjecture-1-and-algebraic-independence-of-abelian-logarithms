import Q484.HeightDisk.DiskValue
import Q484.HeightDisk.TranslateJet

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option maxHeartbeats 1400000

theorem UnitBound.gauss {p : ℝ} (hp : 1 ≤ p) {S : PowerSeries K}
    (hs : UnitBound (p^5) S) (n : ℕ) :
    ‖coeff n S‖ * ((p^6)⁻¹)^n ≤ (p⁻¹)^n := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine (mul_le_mul_of_nonneg_right (hs.2 n) (by positivity : 0 ≤ ((p^6)⁻¹)^n)).trans ?_
  rw [← mul_pow,show p^5 * (p^6)⁻¹ = p⁻¹ by field_simp]

theorem translatedGauss (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (A T : PowerSeries K) (a₁ b₂ : K)
    (hA : constantCoeff A = 1) (ha : ∀ n, ‖coeff n A‖ ≤ 1)
    (ht : UnitBound (p:ℝ) T) (ha₁ : coeff 1 A = -a₁)
    (ht₁ : coeff 1 T = -a₁ / 2) (hb₂ : ‖b₂‖ ≤ 1)
    {x y b : ℕ → K} {g₂ u v : K} (jet : HJet x y b g₂)
    (hx : ‖x 0‖ ≤ (p:ℝ)^2) (hy : ‖y 0‖ ≤ (p:ℝ)^2)
    (hb : ‖b 0‖ ≤ (p:ℝ)^2) (hg : ‖g₂ / 2‖ ≤ (p:ℝ)^3)
    (hu : ‖u‖ ≤ ((p:ℝ)^6)⁻¹) (hv : ‖v‖ ≤ ((p:ℝ)^6)⁻¹) :
    let S := scalarSeries (longX A T b₂) *
      hExpSeries (hJetKernel (jetShift x u) (jetShiftB b u v 0))
    UnitBound ((p:ℝ)^5) S ∧ UnitBound ((p:ℝ)^5) S⁻¹ ∧
    (∀ n : ℕ, ‖coeff n S‖ * (((p:ℝ)^6)⁻¹)^n ≤ ((p:ℝ)⁻¹)^n ∧
      ‖coeff n S⁻¹‖ * (((p:ℝ)^6)⁻¹)^n ≤ ((p:ℝ)⁻¹)^n) ∧
    ∀ q : K, ‖q‖ ≤ ((p:ℝ)^6)⁻¹ → hValue S q * hValue S⁻¹ q = 1 := by
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  have hp3 : 1 ≤ (p:ℝ)^3 := one_le_pow₀ hp1
  have h23 : (p:ℝ)^2 ≤ (p:ℝ)^3 := pow_le_pow_right₀ hp1 (by decide)
  obtain ⟨hxu,_,hbu⟩ := translateJet_bounds p jet (hx.trans h23)
    ((hy.trans h23).trans (le_self_pow₀ hp3 (by decide : (2:ℕ) ≠ 0)))
    (hb.trans h23) (hg.trans (le_self_pow₀ hp3 (by decide : (3:ℕ) ≠ 0))) hu hv
  have hc := (longUnits p A T a₁ b₂ hA ha ht ha₁ ht₁ hb₂).2.2.2.2.2.2
  have hs := kernel_unit p _ _ _ hxu hbu hc
  have hi := hs.inv (one_le_pow₀ hp1)
  exact ⟨hs,hi,fun n => ⟨hs.gauss hp1 n,hi.gauss hp1 n⟩,
    fun _ hq => hs.hValue_inv (by exact_mod_cast hp.out.two_le) hq⟩

#print axioms translatedGauss
end Q484.HeightDisk
