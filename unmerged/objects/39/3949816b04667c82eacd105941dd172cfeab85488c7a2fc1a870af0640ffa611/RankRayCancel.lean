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
  <;> ring

end Q484.HeightDisk

