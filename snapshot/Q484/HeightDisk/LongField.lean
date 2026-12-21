import Q484.HeightDisk.UnitOps

namespace Q484.HeightDisk
open PowerSeries
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]

noncomputable def longField (E : WeierstrassCurve K) (W : PowerSeries K) : PowerSeries K :=
  1 - X * C E.a₁ - X^2 * C E.a₂ - X^3 * (C (2*E.a₃) * W) -
    X^4 * (C (2*E.a₄) * W) - X^6 * (C (3*E.a₆) * (W*W))

private theorem ibMul {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x*y‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hy).trans hx

private theorem ibAdd {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x+y‖ ≤ 1 :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)

private theorem ibSub {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x-y‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  exact ibAdd hx (by rwa [norm_neg])

private theorem ibShift {F : PowerSeries K} (h : ∀ i, ‖coeff i F‖ ≤ 1) (d n : ℕ) :
    ‖coeff n (X^d * F)‖ ≤ 1 := by
  induction d generalizing n with
  | zero => simpa using h n
  | succ d ih =>
    rw [pow_succ', mul_assoc]
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff]
    | succ n => rw [coeff_succ_X_mul]; exact ih n

private theorem ibC {x : K} (hx : ‖x‖ ≤ 1) (n : ℕ) : ‖coeff n (C x)‖ ≤ 1 := by
  rw [coeff_C]
  split <;> simp [hx]

theorem longField_bound (E : WeierstrassCurve K) (W : PowerSeries K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1) (hw : UnitBound 1 W) :
    UnitBound 1 (longField E W) ∧ coeff 1 (longField E W) = -E.a₁ := by
  have ht : ‖(2 : K)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K 2
  have hu : ‖(3 : K)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K 3
  refine ⟨⟨by simp [longField], fun n => ?_⟩, ?_⟩
  · simp only [longField, map_sub, one_pow]
    refine ibSub (ibSub (ibSub (ibSub (ibSub ?_ ?_) (ibShift (ibC h2) 2 n)) ?_) ?_) ?_
    · rw [coeff_one]; split <;> simp
    · simpa using ibShift (ibC h1) 1 n
    · apply ibShift
      intro i
      rw [coeff_C_mul]
      exact ibMul (ibMul ht h3) (by simpa using hw.2 i)
    · apply ibShift
      intro i
      rw [coeff_C_mul]
      exact ibMul (ibMul ht h4) (by simpa using hw.2 i)
    · apply ibShift
      intro i
      rw [coeff_C_mul]
      exact ibMul (ibMul hu h6) (by simpa using (hw.mul hw le_rfl).2 i)
  · simp [longField, pow_succ', mul_assoc, coeff_succ_X_mul, coeff_zero_eq_constantCoeff,
      coeff_one]

theorem long_b_integral (E : WeierstrassCurve K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) : ‖E.b₂‖ ≤ 1 ∧ ‖E.b₄‖ ≤ 1 := by
  have ht : ‖(2 : K)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K 2
  have hf : ‖(4 : K)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K 4
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, sq]
  constructor <;> apply ibAdd <;> apply ibMul <;> assumption

#print axioms longField_bound
#print axioms long_b_integral
end Q484.HeightDisk
