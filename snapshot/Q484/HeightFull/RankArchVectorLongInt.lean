import Q484.HeightFull.RankArchVectorDiskInt
import Q484.HeightFull.LongDiskZeta
import Q484.HeightDisk.ZetaLaw
namespace Q484.HeightDisk
open scoped Classical
open PowerSeries
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option maxHeartbeats 2000000
theorem rankArchVectorLongInt {G : Type} [AddCommGroup G]
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) [E.IsElliptic] (W T : PowerSeries K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (H : AddSubgroup E.toAffine.Point) (e : parameterDisk p K ≃+ H)
    (he : ∀ q : parameterDisk p K, (e q).val = longGroupPoint E W T q.val)
    (π : G →+ E.toAffine.Point) (b : G → K)
    (law : ∀ a d, π a ≠ 0 → π d ≠ 0 → π a + π d ≠ 0 →
      b (a+d) = b a + b d - (longAffineSlope E (π a) (π d) + E.a₁/2))
    (axis : ∀ a d, π a = 0 ∨ π d = 0 ∨ π a + π d = 0 → b (a+d) = b a + b d)
    (N : ℕ) (cop : ¬ p ∣ N) (R Y P : G) (m : ℤ)
    (kill : N • R = 0) (div : N • Y = m • P)
    (q r : parameterDisk p K) (hq : π (Y-R) = (e q).val) (hr : π P = (e r).val)
    (small : ‖b P + longL E W T r.val‖ ≤ ((p:ℝ)^6)⁻¹) :
    ∃ v : K, ‖v‖ ≤ ((p:ℝ)^6)⁻¹ ∧ (N:K)*v = (m:K)*(b P + longL E W T r.val) ∧
      b Y = b R + v - longL E W T q.val - longDiskSlope E (π R) (e q).val := by
  obtain ⟨h0,hz⟩ := longDiskZeta E W T hw hflow H e he
    (zetaLaw p E W T h1 h2 h3 h4 h6 hw hflow)
  exact rankArchVectorDiskInt p H e π b (fun z => longL E W T z.val) h0 (longDiskSlope E)
    (longDiskSlopeLaw E π b law axis) hz N cop R Y P m kill div q r hq hr small
#print axioms rankArchVectorLongInt
end Q484.HeightDisk


