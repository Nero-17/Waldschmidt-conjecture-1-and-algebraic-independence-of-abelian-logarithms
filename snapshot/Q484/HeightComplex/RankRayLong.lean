import Q484.HeightComplex.RankRayScaled
namespace Q484.HeightDisk
open Q484.HeightComplex Q484.HeightGrid PowerSeries NormedSpace
variable {K : Type} [NormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
theorem rankRayLong (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {x y b : ℕ → K} {g₂ z t q : K} (jet : HJet x y b g₂)
    (hx : ‖x 0‖ ≤ (p:ℝ)^3) (hy : ‖y 0‖ ≤ ((p:ℝ)^3)^2)
    (hb : ‖b 0‖ ≤ (p:ℝ)^3) (hg : ‖g₂ / 2‖ ≤ ((p:ℝ)^3)^3)
    (A T : PowerSeries K) (a₁ b₂ : K)
    (hA : constantCoeff A = 1) (ha : ∀ n, ‖coeff n A‖ ≤ 1)
    (hT : UnitBound (p:ℝ) T) (ha₁ : coeff 1 A = -a₁)
    (ht₁ : coeff 1 T = -a₁ / 2) (hb₂ : ‖b₂‖ ≤ 1)
    (hz : ‖z‖ ≤ ((p:ℝ)^6)⁻¹) (ht : ‖t‖ ≤ ((p:ℝ)^6)⁻¹) (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹)
    (nz : z ≠ 0) (nq : q ≠ 0)
    : let F := longX A T b₂
    ∀ (hm : -(hValue (zetaSeries F) z/z+hValue (zetaSeries F) q/q+jetShiftB b (z+q) 0 0-b 0) ≠ 0)
    (ray : rayLeft (X * sigmaSeries F) (hExpSeries (hJetKernel x (b 0))) z q =
      rayRight (X * sigmaSeries F) (hExpSeries (hJetKernel x (b 0))) z q),
    let S := sigmaSeries F
    let V := hExpSeries (hJetKernel x (b 0))
    let m := -(hValue (zetaSeries F) z/z+hValue (zetaSeries F) q/q+jetShiftB b (z+q) 0 0-b 0)
    hValue (scalarSeries F * hExpSeries (hJetKernel (jetShift x z) (jetShiftB b z t 0))) q =
      hValue (scalarSeries F * V) q * ((q*hValue (sSeries F) q) * ((z+q)*hValue S (z+q)) /
        (z*hValue S z*(q*hValue S q))*exp (-t*q)) / (-(q*hValue (sSeries F) q)*m) := by
  intro F hm ray S V m
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.out.two_le
  have hp1 : 1 ≤ (p:ℝ) := by linarith

  obtain ⟨hF,_,_,hs,_,he,hc⟩ := longUnits p A T a₁ b₂ hA ha hT ha₁ ht₁ hb₂
  exact rankRayGaussScaled (rankRayGauss p jet hx hy hb hg F hF he (scalarSeries F) hc
    hz ht hq nz nq hm ray)
    (norm_ne_zero_iff.mp (by rw [(he.disk hp2 (by decide : 3 ≤ 5)).1.norm_hValue hq]; exact one_ne_zero))
    (q*hValue (sSeries F) q) (mul_ne_zero nq (norm_ne_zero_iff.mp (by
      rw [(hs.disk hp2 (by decide : 2 ≤ 5)).1.norm_hValue hq]; exact one_ne_zero)))
#print axioms rankRayLong
end Q484.HeightDisk
