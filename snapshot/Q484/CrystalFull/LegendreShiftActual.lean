import Q484.CrystalFull.LegendreShiftCurve
import Q484.CrystalFull.TransportShort
namespace Q484.Crystal
open WeierstrassCurve
noncomputable section
set_option maxHeartbeats 1800000

def legendreShiftModel {A : Type*} [CommRing A] (t : A) : WeierstrassCurve A :=
  ⟨0,-(1+t),0,t,0⟩

variable {K : Type} [Field K] [CharZero K]

theorem legendreShiftModel_invariants (t : K) :
    (legendreShiftModel t).c₄ / 12 = -4 * (t-(1+t)^2/3) ∧
    (legendreShiftModel t).c₆ / 216 = -4 * (t*(1+t)/3-2*(1+t)^3/27) ∧
    (legendreShiftModel t).Δ = 16*t^2*(t-1)^2 := by
  simp only [c₄,c₆,Δ,b₂,b₄,b₆,b₈,legendreShiftModel]
  constructor
  · ring
  constructor <;> ring

theorem legendreShiftF_inverse (t₀ t : K) (L : Matrix (Fin 2) (Fin 2) K)
    (hL : IsUnit L.det) :
    legendreShiftF t₀ t L⁻¹ = legendreShiftR t * L * legendreShiftRInv t₀ := by
  have h : L⁻¹⁻¹ = L := by
    calc
      _ = L⁻¹⁻¹ * (L⁻¹ * L) := by rw [Matrix.nonsing_inv_mul L hL,mul_one]
      _ = L := by rw [← mul_assoc,Matrix.nonsing_inv_mul _ (by rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv]; exact hL.inv),one_mul]
  rw [legendreShiftF,h]

theorem legendreShift_gauge (t : K) :
    legendreShiftR t * traceGauge (-((1+t)/3)) = traceGauge (-t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [traceGauge,legendreShiftR,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem legendreShift_short_entry {L : Type} [NormedField L] [CharZero L] [IsUltrametricDist L]
    (t : traceTransportBall L) :
    transportShortEntry (legendreShiftModel t).toAffine = (1+(t:L))/3 := by
  change -(((0 : traceTransportBall L):L)^2 + 4*((-(1+t) : traceTransportBall L):L))/12 = _
  simp only [Subring.coe_zero,Subring.coe_neg,Subring.coe_add,Subring.coe_one]
  ring

#print axioms legendreShiftModel_invariants
#print axioms legendreShiftF_inverse
#print axioms legendreShift_gauge
#print axioms legendreShift_short_entry
end
end Q484.Crystal
