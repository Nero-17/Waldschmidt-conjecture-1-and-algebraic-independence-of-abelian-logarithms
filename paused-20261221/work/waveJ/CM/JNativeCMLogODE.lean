import JACMJoin
import Mathlib

namespace Q484.JointCrystal

variable {K A : Type*} [NormedField K] [CharZero K] [CommRing A] [Algebra K A]

theorem cmNormalizedLog_eq_hpLog_of_derivative
    (D : Derivation K A A) (v : A →ₐ[K] K)
    (X Y b : A) (g t : K) (L Z : PowerSeries K)
    (hX : D X = Y) (hY : D Y = 6 * X^2 - algebraMap K A (g/2))
    (hb : D b = X) (hinit : v b = t - PowerSeries.coeff 0 Z)
    (hL : PowerSeries.derivative L = Z)
    (hZ : PowerSeries.derivative Z = -PowerSeries.mk
      (fun n => v ((D.toLinearMap ^ n) X) / (n.factorial : K))) :
    cmNormalizedLogCoeffs (fun n => PowerSeries.coeff n L) t =
      cmHpLog (v X) (v Y) (v b) g := by
  refine cmNormalizedLog_eq_hpLog D v X Y b g t
    (fun n => PowerSeries.coeff n L) (fun n => PowerSeries.coeff n Z)
    hX hY hb hinit ?_ ?_
  · intro n
    have e := congrArg (PowerSeries.coeff n) hL
    rw [PowerSeries.coeff_derivative] at e
    simpa only [Nat.cast_add, Nat.cast_one, mul_comm] using e
  · intro n
    have e := congrArg (PowerSeries.coeff n) hZ
    rw [PowerSeries.coeff_derivative, map_neg, PowerSeries.coeff_mk] at e
    simpa only [Nat.cast_add, Nat.cast_one, mul_comm] using e

end Q484.JointCrystal
