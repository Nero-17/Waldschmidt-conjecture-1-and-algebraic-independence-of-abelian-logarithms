import Q484.HeightDisk.FrameRatio
import Q484.HeightDisk.TranslatedGauss

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option maxHeartbeats 1700000

theorem norm_g₂_long (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (b₂ b₄ g₂ : K) (hb₂ : ‖b₂‖ ≤ 1) (hb₄ : ‖b₄‖ ≤ 1)
    (hg : g₂ / 2 = 6 * (b₂ / 12)^2 - b₄) : ‖g₂ / 2‖ ≤ (p:ℝ)^3 := by
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  rw [hg,show 6 * (b₂ / 12)^2 = b₂ / 12 * (b₂ * (2:K)⁻¹) by ring,sub_eq_add_neg]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  rw [norm_mul,norm_mul,norm_neg]
  refine max_le ?_ (hb₄.trans (one_le_pow₀ hp1))
  rw [show (p:ℝ)^3 = (p:ℝ)^2*p by ring]
  exact mul_le_mul (norm_b₂_div_twelve p b₂ hb₂)
    ((mul_le_of_le_one_left (norm_nonneg _) hb₂).trans (disk_inv_two p)) (by positivity) (by positivity)

theorem longFrame (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (A T : PowerSeries K) (a₁ b₂ : K)
    (hA : constantCoeff A = 1) (ha : ∀ n, ‖coeff n A‖ ≤ 1)
    (ht : UnitBound (p:ℝ) T) (ha₁ : coeff 1 A = -a₁)
    (ht₁ : coeff 1 T = -a₁ / 2) (hb₂ : ‖b₂‖ ≤ 1)
    (z t q : K) (hz : ‖z‖ ≤ ((p:ℝ)^6)⁻¹) (ht' : ‖t‖ ≤ ((p:ℝ)^6)⁻¹)
    (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) :
    let F := longX A T b₂
    let U := sSeries F
    let V := sigmaSeries F
    let S := scalarSeries F
    rationalFrame S z t q =
      hValue U q * hValue U z / hValue U (z+q) *
      (hValue V (z+q) / (hValue V z * hValue V q)) * frameExp t q ∧
    ‖rationalFrame S z t q‖ = 1 ∧ rationalFrame S 0 t q = frameExp t q ∧
    rationalFrame S 0 0 q = 1 := by
  obtain ⟨_,_,_,hu,_,hv,hs⟩ := longUnits p A T a₁ b₂ hA ha ht ha₁ ht₁ hb₂
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.out.two_le
  exact ⟨rationalFrame_eq hp2
    (hu.mono (one_le_pow₀ hp1) (pow_le_pow_right₀ hp1 (by decide : 2 ≤ 3))) hv z t q hz hq,
    frameDisk p _ hs z t q hz ht' hq⟩

#print axioms longFrame
#print axioms norm_g₂_long
end Q484.HeightDisk
