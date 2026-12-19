import Mathlib

namespace Q484.CrystalFull
open PowerSeries
variable {S : Type*} [CommRing S] [Algebra ℚ S]

private theorem jet_series_ext {f g : PowerSeries S}
    (hd : derivative f = derivative g) (hc : constantCoeff f = constantCoeff g) : f = g := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simpa only [coeff_zero_eq_constantCoeff] using hc
  | succ n =>
    have hu : IsUnit ((n : S) + 1) := by
      simpa only [map_add,map_natCast,map_one] using
        (isUnit_iff_ne_zero.mpr (by positivity : (n : ℚ)+1 ≠ 0)).map (algebraMap ℚ S)
    have h := congrArg (coeff n) hd
    rw [coeff_derivative,coeff_derivative] at h
    apply hu.mul_right_cancel
    simpa only [Nat.cast_succ,mul_comm] using h

theorem jetInvariantCurve (X Y : PowerSeries S) (c B : S)
    (hx : derivative X = Y) (hy : derivative Y = 6*X^2 - C c)
    (h₀ : constantCoeff Y ^ 2 =
      4 * constantCoeff X ^ 3 - 2*c*constantCoeff X - B) :
    Y^2 = 4*X^3 - 2*C c*X - C B := by
  apply jet_series_ext
  · have h₂ : derivative (2 : PowerSeries S) = 0 := by
      rw [← map_ofNat (C : S →+* PowerSeries S) 2,derivative_C]
    have h₄ : derivative (4 : PowerSeries S) = 0 := by
      rw [← map_ofNat (C : S →+* PowerSeries S) 4,derivative_C]
    simp only [pow_succ,pow_zero,one_mul,map_sub,Derivation.leibniz,smul_eq_mul,
      derivative_C,h₂,h₄,hx,hy]
    ring
  · simpa [map_ofNat] using h₀

end Q484.CrystalFull
