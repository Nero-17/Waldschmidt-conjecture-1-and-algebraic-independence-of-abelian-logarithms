import Q484.HeightFull.TranslatedHValue
import Q484.HeightFull.HValueCommonLaw
namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K]
set_option maxHeartbeats 900000

theorem shiftInitialExp [CompleteSpace K] (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (A T : PowerSeries K) (a₁ b₂ : K)
    (hA : constantCoeff A = 1) (ha : ∀ n, ‖coeff n A‖ ≤ 1)
    (ht : UnitBound (p:ℝ) T) (ha₁ : coeff 1 A = -a₁)
    (ht₁ : coeff 1 T = -a₁ / 2) (hb₂ : ‖b₂‖ ≤ 1)
    {x y b : ℕ → K} {g₂ u v : K} (jet : HJet x y b g₂)
    (hx : ‖x 0‖ ≤ (p:ℝ)^2) (hy : ‖y 0‖ ≤ (p:ℝ)^2)
    (hb : ‖b 0‖ ≤ (p:ℝ)^2) (hg : ‖g₂ / 2‖ ≤ (p:ℝ)^3)
    (hu : ‖u‖ ≤ ((p:ℝ)^6)⁻¹) (hv : ‖v‖ ≤ ((p:ℝ)^6)⁻¹) (q : K) (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) :
    hValue (initialH (longX A T b₂) (jetShift x u 0) (jetShift y u 0) (jetShiftB b u v 0) g₂) q =
      hValue (sSeries (longX A T b₂)) q / hValue (sigmaSeries (longX A T b₂)) q *
      NormedSpace.exp (hValue (hJetKernel (jetShift x u) (jetShiftB b u v 0)) q) := by
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  have hp3 : 1 ≤ (p:ℝ)^3 := one_le_pow₀ hp1
  have h23 : (p:ℝ)^2 ≤ (p:ℝ)^3 := pow_le_pow_right₀ hp1 (by decide)
  have shifted := (translateJet p jet (hx.trans h23)
    ((hy.trans h23).trans (le_self_pow₀ hp3 (by decide : (2:ℕ) ≠ 0)))
    (hb.trans h23) (hg.trans (le_self_pow₀ hp3 (by decide : (3:ℕ) ≠ 0))) hu hv).1
  obtain ⟨init,hx0,hy0,hb0⟩ := initial_spec (jetShift x u 0) (jetShift y u 0) (jetShiftB b u v 0) g₂
  have e := funext fun n => (init.uniq shifted hx0 hy0 hb0 n).1
  rw [initialH,e]
  exact translated_hValue_exp p A T a₁ b₂ hA ha ht ha₁ ht₁ hb₂ jet hx hy hb hg hu hv q hq
#print axioms shiftInitialExp
end Q484.HeightDisk
