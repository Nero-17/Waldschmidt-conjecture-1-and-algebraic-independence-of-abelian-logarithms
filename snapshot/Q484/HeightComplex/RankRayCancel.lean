import Q484.HeightComplex.RankRaySpecialize
import Q484.HeightComplex.RankJetValues
namespace Q484.HeightDisk
open Q484.HeightComplex Q484.HeightGrid PowerSeries NormedSpace
variable {K : Type} [NormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
set_option maxHeartbeats 1800000

private theorem rayCancel {L : Type} [Field L]
    {z q sz sq sr vz vq vr dz dq d₀ dr e u v : L}
    (hz : z ≠ 0) (hq : q ≠ 0) (hsz : sz ≠ 0) (hsq : sq ≠ 0)
    (hvz : vz ≠ 0) (hvq : vq ≠ 0) (hv : v ≠ 0)
    (hm : dz/z+dq/q+dr-d₀ ≠ 0)
    (h : sr*vz*vq = (dz*sz*(q*sq) + z*sz*(dq*sq))*vr +
      z*sz*(q*sq)*(-d₀*vr - -dr*vr))
    (ratio : u/v = e*vr/(vz*vq)) :
    u = v*(sq*sr/(z*sz*(q*sq))*e)/(-sq* (-(dz/z+dq/q+dr-d₀))) := by
  have cross : sr*vz*vq = z*sz*(q*sq)*(dz/z+dq/q+dr-d₀)*vr := by
    rw [h]
    field_simp
    ring
  rw [(div_eq_iff hv).mp ratio,neg_mul_neg]
  generalize H : dz/z+dq/q+dr-d₀ = m at *
  rw [show sr = z*sz*(q*sq)*m*vr/(vz*vq) from (eq_div_iff (mul_ne_zero hvz hvq)).mpr (by rw [← mul_assoc]; exact cross)]
  field_simp
theorem rankRayGauss (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {x y b : ℕ → K} {g₂ z t q : K} (jet : HJet x y b g₂)
    (hx : ‖x 0‖ ≤ (p:ℝ)^3) (hy : ‖y 0‖ ≤ ((p:ℝ)^3)^2)
    (hb : ‖b 0‖ ≤ (p:ℝ)^3) (hg : ‖g₂ / 2‖ ≤ ((p:ℝ)^3)^3)
    (F : PowerSeries K) (hF : UnitBound (p:ℝ) F) (hs : UnitBound ((p:ℝ)^3) (sigmaSeries F))
    (T : PowerSeries K) (hT : UnitBound ((p:ℝ)^3) T)
    (hz : ‖z‖ ≤ ((p:ℝ)^6)⁻¹) (ht : ‖t‖ ≤ ((p:ℝ)^6)⁻¹) (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹)
    (nz : z ≠ 0) (nq : q ≠ 0)
    (hm : -(hValue (zetaSeries F) z/z+hValue (zetaSeries F) q/q+jetShiftB b (z+q) 0 0-b 0) ≠ 0)
    (ray : rayLeft (X * sigmaSeries F) (hExpSeries (hJetKernel x (b 0))) z q =
      rayRight (X * sigmaSeries F) (hExpSeries (hJetKernel x (b 0))) z q) :
    let S := sigmaSeries F
    let V := hExpSeries (hJetKernel x (b 0))
    let m := -(hValue (zetaSeries F) z/z+hValue (zetaSeries F) q/q+jetShiftB b (z+q) 0 0-b 0)
    hValue (T * hExpSeries (hJetKernel (jetShift x z) (jetShiftB b z t 0))) q =
      hValue (T * V) q * (hValue S q * ((z+q)*hValue S (z+q)) /
        (z*hValue S z*(q*hValue S q))*exp (-t*q)) / (-hValue S q*m) := by
  intro S V m
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.out.two_le
  have hp1 : 1 ≤ (p:ℝ) := by linarith
  have hk := rankJetCoeff p x (b 0) (fun n => (jet.bound (one_le_pow₀ hp1) hx hy hb hg n).1) hb
  have hv := sigmaExp_bound p _ _ (one_le_pow₀ hp1) (hJetKernel_zero x (b 0)) hk
  rw [← pow_succ] at hv
  have vs : UnitBound ((p:ℝ)^5) V := hv
  have ss := hs.mono (one_le_pow₀ hp1) (pow_le_pow_right₀ hp1 (by decide : 3 ≤ 5))
  have n {P : PowerSeries K} (h : UnitBound ((p:ℝ)^5) P) {w : K} (hw : ‖w‖ ≤ ((p:ℝ)^6)⁻¹) :
      hValue P w ≠ 0 := left_ne_zero_of_mul_eq_one (h.hValue_inv hp2 hw)
  have ev := fun {w : K} (hw : ‖w‖ ≤ ((p:ℝ)^6)⁻¹) => rankJetValues p jet hx hy hb hg F hF hs hw
  obtain ⟨az,bz,cz,_⟩ := ev hz
  obtain ⟨aq,bq,cq,_⟩ := ev hq
  obtain ⟨ar,br,_,er⟩ := ev ((IsUltrametricDist.norm_add_le_max z q).trans (max_le hz hq))
  have e₀ := (ev (w:=0) (by rw [norm_zero]; positivity)).2.2.2
  have v0 : hValue V 0 = 1 := by
    unfold hValue
    rw [tsum_eq_single 0]
    · simp [coeff_zero_eq_constantCoeff,vs.1]
    · intro n hn
      simp [zero_pow hn]
  have b0 : jetShiftB b 0 0 0 = b 0 := by
    simp only [jetShiftB,jetShift,if_true,add_zero,zero_add]
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [zero_pow hn]
  change hValue (hExpSeries (hJetKernel x (b 0))) 0 = 1 at v0
  rw [b0,v0,mul_one] at e₀
  exact rayCancel nz nq (n ss hz) (n ss hq) (n vs hz) (n vs hq)
    (n ((hT.mono (one_le_pow₀ hp1) (pow_le_pow_right₀ hp1 (by decide : 3 ≤ 5))).mul vs
      (one_le_pow₀ hp1)) hq) (neg_ne_zero.mp hm)
    (rayValue ray az aq ar bz bq br cz cq e₀ er)
    (rankJetRatio p jet hx hy hb hg T hT hz ht hq)

#print axioms rankRayGauss


end Q484.HeightDisk

