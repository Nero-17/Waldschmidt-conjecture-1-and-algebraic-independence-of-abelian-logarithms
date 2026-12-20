import Q484.HeightFull.ShortBForm
import Q484.HeightFull.HValueReceiveLaw
namespace Q484.Height
open PowerSeries Q484.HeightDisk Q484.HeightGrid
variable {L : Type} [NormedField L] [CharZero L] [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 1400000

theorem hValue_shift_b {F B K : PowerSeries L} {b : ℕ → L} {q x y xq yq : L} {r : ℝ}
    (v : L) (hn : q ≠ 0) (hne : x ≠ xq)
    (ha : Specializes q r F (q^2*xq)) (hb : Specializes q r B (q^3*yq))
    (hk : Specializes q r (derivative K) (-jetShift b q 0))
    (hz : Specializes q r (derivative (sigmaLog F)) (hValue (derivative (sigmaLog F)) q))
    (form : C 2 * (X^2*C x - F) *
      (X * (derivative K - derivative (sigmaLog F) - C (-(b 0))) - C 1) =
      X^3*C y - B) :
    jetShiftB b q v 0 = b 0 + v - q⁻¹ - hValue (derivative (sigmaLog F)) q -
      (y-yq)/(2*(x-xq)) := by
  have hv := Specializes.variableX ha.1 ha.2.1
  have hC := Specializes.const ha.1 ha.2.1
  have h2 : Specializes q r (X^2) (q^2) := by simpa [pow_two] using hv.mul hv
  have h3 : Specializes q r (X^3) (q^3) := by simpa only [pow_succ] using h2.mul hv
  have hd := (h2.mul (hC x)).sub ha
  have h := (((hC 2).mul hd).mul ((hv.mul ((hk.sub hz).sub (hC (-(b 0))))).sub
    (hC 1))).eq ((h3.mul (hC y)).sub hb) form
  have ne := sub_ne_zero.mpr hne
  simp only [jetShiftB,ite_true]
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (two_ne_zero (α := L)) ne) (pow_ne_zero 3 hn))
  have aux : 2*(x-xq)*q^3*((y-yq)/(2*(x-xq))) = q^3*(y-yq) := by field_simp
  rw [mul_sub (2*(x-xq)*q^3),aux]
  have aux' : 2*(x-xq)*q^3*(b 0 + v - q⁻¹ - hValue (derivative (sigmaLog F)) q) =
      2*(x-xq)*q^3*(b 0 + v - hValue (derivative (sigmaLog F)) q) - 2*(x-xq)*q^2 := by
    field_simp
    ring
  rw [aux']
  linear_combination -h
#print axioms hValue_shift_b
end Q484.Height

