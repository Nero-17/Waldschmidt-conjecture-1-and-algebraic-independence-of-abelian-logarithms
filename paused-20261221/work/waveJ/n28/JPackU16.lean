import JActualU16

namespace Q484.Signed

theorem signed_regulator_ratios {k K L : Type*} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra K L] [CharZero K]
    (x y : Bool → L) (z : Bool → K) (pair : K) (u v : Bool → K) (n : ℕ)
    (hx : AlgebraicIndependent K x) (hz : AlgebraicIndependent k z)
    (hp : pair ≠ 0) (hu : ∀ i, u i ≠ 0)
    (hdet : u false * v true - u true * v false ≠ 0)
    (hy : ∀ i, y i = algebraMap K L ((-2 / pair) ^ n) *
      (algebraMap K L (z false) + ((x false - algebraMap K L (v i / u i)) / x true) *
        algebraMap K L (z true))) :
    IntermediateField.adjoin K (Set.range y) = IntermediateField.adjoin K (Set.range x) ∧
    AlgebraicIndependent K y := by
  have hs : (-2 / pair) ^ n ≠ 0 := pow_ne_zero n (div_ne_zero (by norm_num) hp)
  have hr : v true / u true ≠ v false / u false := by
    intro he
    have hcross := (div_eq_div_iff (hu true) (hu false)).mp he
    apply hdet
    apply sub_eq_zero.mpr
    rw [mul_comm (u false), hcross, mul_comm]
  exact regulator_field_and_independence x y (z false) (z true)
    ((-2 / pair) ^ n) (fun i => v i / u i) hx hs (hz.ne_zero true) (hx.ne_zero true) hr hy

end Q484.Signed
