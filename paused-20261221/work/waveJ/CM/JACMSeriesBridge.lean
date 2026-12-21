import Mathlib.Algebra.BigOperators.NatAntidiagonal
import JACMSeries

namespace Q484.JointCrystal
variable {K : Type*} [Field K] [CharZero K]

-- The hypothesis is a series identity, before coefficient extraction.
theorem cmHpODE_coeff (D E : PowerSeries K)
    (h : PowerSeries.derivative E = D * E) (n : ℕ) :
    ((n : K) + 1) * PowerSeries.coeff (n + 1) E =
      cmHpCauchy (fun i => PowerSeries.coeff i D)
        (fun i => PowerSeries.coeff i E) n := by
  have t := congrArg (PowerSeries.coeff n) h
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at t
  simpa only [cmHpCauchy, Nat.cast_add, Nat.cast_one, mul_comm] using t

theorem cmHpODE_three (a : ℕ → K) (D E : PowerSeries K) (b x y : K)
    (ha : a 0 = 1) (he : PowerSeries.coeff 0 E = 1)
    (hb : PowerSeries.coeff 0 D = -b) (hx : PowerSeries.coeff 1 D = -x)
    (hy : PowerSeries.coeff 2 D = -y / 2)
    (h : PowerSeries.derivative E = D * E) :
    cmHpCauchy a (fun i => PowerSeries.coeff i E) 0 = 1 ∧
    cmHpCauchy a (fun i => PowerSeries.coeff i E) 1 = a 1 - b ∧
    cmHpCauchy a (fun i => PowerSeries.coeff i E) 2 =
      a 2 - b * a 1 + (b^2 - x) / 2 ∧
    cmHpCauchy a (fun i => PowerSeries.coeff i E) 3 =
      a 3 - b * a 2 + a 1 * (b^2 - x) / 2 +
        (-b^3 + 3*b*x - y) / 6 :=
  cmHpProduct_three a (fun i => PowerSeries.coeff i D)
    (fun i => PowerSeries.coeff i E) b x y ha he hb hx hy (cmHpODE_coeff D E h)

end Q484.JointCrystal
