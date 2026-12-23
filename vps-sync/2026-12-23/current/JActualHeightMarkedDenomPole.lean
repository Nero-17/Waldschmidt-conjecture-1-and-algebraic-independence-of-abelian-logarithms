import Q484.Height.BernardiDenom
namespace Q484.Height
theorem actualBernardiDenomPositive (p : ℕ) [Fact p.Prime]
    (x : ℚ) (d : ℕ) (hd : 0 < d) (hden : x.den = d ^ 2)
    (hx : bernardiVal p x < 0) :
    0 < padicValRat p (d : ℚ) ∧
      Nat.Coprime x.num.natAbs x.den ∧ Nat.Coprime x.num.natAbs d := by
  have he := bernardi_denom p x d hd hden
  rw [min_eq_right hx.le] at he
  have hneg : ((-2 * padicValRat p (d : ℚ) : ℤ) : WithTop ℤ) <
      ((0 : ℤ) : WithTop ℤ) := by
    rw [← he]
    exact hx
  have hneg' : -2 * padicValRat p (d : ℚ) < 0 := WithTop.coe_lt_coe.mp hneg
  refine ⟨by omega, x.reduced, ?_⟩
  have hr : Nat.Coprime x.num.natAbs (d ^ 2) := by rw [← hden]; exact x.reduced
  exact hr.of_dvd_right (by rw [pow_two]; exact dvd_mul_right d d)
end Q484.Height
