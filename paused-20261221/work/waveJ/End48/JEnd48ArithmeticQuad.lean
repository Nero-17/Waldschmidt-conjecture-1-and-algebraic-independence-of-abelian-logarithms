import Mathlib

namespace Q484.Curve
open Polynomial

theorem end48_quintic_coprime_quad :
    IsCoprime (X ^ 5 - X ^ 3 - 1 : Polynomial (ZMod 2)) (X ^ 2 + X + 1) := by
  refine ⟨X, -(X ^ 4 - X ^ 3 - X ^ 2 + 2 * X - 1), ?_⟩
  have htwo : (2 : Polynomial (ZMod 2)) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (Polynomial.C : ZMod 2 →+* Polynomial (ZMod 2))
      (show (2 : ZMod 2) = 0 by decide)
  calc
    _ = 1 - 2 * (X : Polynomial (ZMod 2)) := by ring
    _ = 1 := by rw [htwo, zero_mul, sub_zero]

theorem end48_quad_not_dvd_quintic :
    ¬ (X ^ 2 + X + 1 : Polynomial (ZMod 2)) ∣ X ^ 5 - X ^ 3 - 1 := by
  intro hd
  obtain ⟨a, b, h⟩ := end48_quintic_coprime_quad
  have hu : IsUnit (X ^ 2 + X + 1 : Polynomial (ZMod 2)) := by
    apply isUnit_of_dvd_one
    have hdvd := dvd_add (dvd_mul_of_dvd_right hd a)
      (dvd_mul_left (X ^ 2 + X + 1 : Polynomial (ZMod 2)) b)
    rw [h] at hdvd
    exact hdvd
  have hz := Polynomial.natDegree_eq_zero_of_isUnit hu
  have hdeg : (X ^ 2 + X + 1 : Polynomial (ZMod 2)).natDegree = 2 := by
    compute_degree!
  omega

end Q484.Curve
