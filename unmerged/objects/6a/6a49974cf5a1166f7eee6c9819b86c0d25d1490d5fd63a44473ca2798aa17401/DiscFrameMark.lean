import Q484.HeightFull.FrameExp
import Q484.HeightDisk.FrameRatio
import Q484.HeightDisk.TranslatedDisk
namespace Q484.Height
open PowerSeries Q484.HeightDisk Q484.HeightGrid
noncomputable section
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

def discSection (U : PowerSeries K) (z : K) := z * hValue U z

theorem discSection_ne {p : ℝ} (hp : 2 ≤ p) {U : PowerSeries K}
    (hu : UnitBound (p^3) U) (z : K) (hz : ‖z‖ ≤ (p^6)⁻¹) (hn : z ≠ 0) :
    discSection U z ≠ 0 := by
  apply mul_ne_zero hn
  exact norm_ne_zero_iff.mp (((hu.disk hp (by decide)).1.norm_hValue hz).trans_ne one_ne_zero)

theorem discFrame_regular {p : ℝ} (hp : 2 ≤ p) {U V : PowerSeries K}
    (hu : UnitBound (p^3) U) (hv : UnitBound (p^3) V)
    (z t q : K) (hz : ‖z‖ ≤ (p^6)⁻¹) (hq : ‖q‖ ≤ (p^6)⁻¹)
    (zn : z ≠ 0) (qn : q ≠ 0) (sn : z+q ≠ 0) :
    discSection U z / discSection U (z+q) *
      (discSection U q * discSection V (z+q) / (discSection V z * discSection V q) * frameExp t q) =
      Q484.HeightDisk.rationalFrame (U * V⁻¹) z t q := by
  rw [rationalFrame_eq hp hu hv z t q hz hq]
  simp only [discSection,div_eq_mul_inv,mul_inv_rev]
  field_simp

set_option maxHeartbeats 2400000 in
theorem discFrame_mark (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (A T : PowerSeries K) (a₁ b₂ : K)
    (hA : constantCoeff A = 1) (ha : ∀ n, ‖coeff n A‖ ≤ 1)
    (ht : UnitBound (p:ℝ) T) (ha₁ : coeff 1 A = -a₁)
    (ht₁ : coeff 1 T = -a₁ / 2) (hb₂ : ‖b₂‖ ≤ 1)
    (z t q : K) (hz : ‖z‖ ≤ ((p:ℝ)^6)⁻¹) (htz : ‖t‖ ≤ ((p:ℝ)^6)⁻¹)
    (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) :
    let F := longX A T b₂
    let s := discSection (sSeries F)
    let σ := discSection (sigmaSeries F)
    let Y := Q484.HeightDisk.rationalFrame (scalarSeries F)
    ‖Y z t q‖ = 1 ∧ Y 0 t q = NormedSpace.exp (-t*q) ∧ Y 0 0 q = 1 ∧
    (z ≠ 0 → q ≠ 0 → z+q ≠ 0 →
      s z ≠ 0 ∧ s (z+q) ≠ 0 ∧ σ z ≠ 0 ∧ σ q ≠ 0 ∧
      s z / s (z+q) * (s q * σ (z+q) / (σ z * σ q) * NormedSpace.exp (-t*q)) = Y z t q) := by
  obtain ⟨_,_,_,hs,_,he,hc⟩ := longUnits p A T a₁ b₂ hA ha ht ha₁ ht₁ hb₂
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.out.two_le
  have hp1 : 1 ≤ (p:ℝ) := by linarith
  obtain ⟨hm,hz0,h00⟩ := frameDisk p _ hc z t q hz htz hq
  rw [← frameExp_eq_exp p t q htz hq]
  refine ⟨hm,hz0,h00,?_⟩
  intro zn qn sn
  have hzq := (IsUltrametricDist.norm_add_le_max z q).trans (max_le hz hq)
  have hs3 : UnitBound ((p:ℝ)^3) (sSeries (longX A T b₂)) :=
    hs.mono (one_le_pow₀ hp1) (pow_le_pow_right₀ hp1 (by decide))
  exact ⟨discSection_ne hp2 hs3 z hz zn,discSection_ne hp2 hs3 _ hzq sn,
    discSection_ne hp2 he z hz zn,discSection_ne hp2 he q hq qn,
    discFrame_regular hp2 hs3 he z t q hz hq zn qn sn⟩
#print axioms discFrame_mark
end
end Q484.Height
