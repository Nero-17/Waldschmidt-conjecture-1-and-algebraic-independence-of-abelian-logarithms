import Mathlib

namespace Q484.Crystal

variable {K D : Type} [Field K] [CharZero K] [Ring D] [Algebra ℚ D]
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

theorem exceptionTwoWordsN6 (N : D →ₐ[ℚ] M₂) (B : M₂) (d j : D)
    {C J : M₂} (hc : B * N d = C * B) (hj : B * N j = J * B)
    (l : List Bool) :
    B * N (l.map (fun t => if t then j else d)).prod =
      (l.map (fun t => if t then J else C)).prod * B := by
  induction l with
  | nil => simp
  | cons t l ih =>
    have h : B * N (if t then j else d) = (if t then J else C) * B := by
      cases t
      · exact hc
      · exact hj
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, map_mul,
      ← mul_assoc, h, mul_assoc, ih, mul_assoc]

theorem exceptionTwoWordsN6_conj (N : D →ₐ[ℚ] M₂) (B : M₂) (det : IsUnit B.det)
    (d j : D) {C J : M₂} (hc : B * N d = C * B) (hj : B * N j = J * B)
    (l : List Bool) :
    B * N (l.map (fun t => if t then j else d)).prod * B⁻¹ =
      (l.map (fun t => if t then J else C)).prod := by
  rw [exceptionTwoWordsN6 N B d j hc hj l, mul_assoc,
    Matrix.mul_nonsing_inv B det, mul_one]

#print axioms exceptionTwoWordsN6_conj
end Q484.Crystal
