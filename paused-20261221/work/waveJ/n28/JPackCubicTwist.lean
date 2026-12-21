import JPackCubicSmooth

namespace Q484.U20Actual
variable {K : Type*} [Field K] [CharZero K]

theorem twist_equation_iff (r X Y Z : K) (hr : r ^ 2 = 5) :
    Y ^ 2 * Z = X ^ 3 - 25 * X * Z ^ 2 ↔
    (Y / (5 * r)) ^ 2 * Z = (X / 5) ^ 3 - (X / 5) * Z ^ 2 := by
  have h125 : (125 : K) ≠ 0 := by norm_num
  have hden : (5 * r) ^ 2 = 125 := by rw [mul_pow,hr]; norm_num
  rw [div_pow,hden]
  have hl : Y ^ 2 / 125 * Z = Y ^ 2 * Z / 125 := by ring
  have hrhs : (X / 5) ^ 3 - X / 5 * Z ^ 2 = (X ^ 3 - 25 * X * Z ^ 2) / 125 := by ring
  rw [hl,hrhs]
  constructor
  · intro h
    rw [h]
  · intro h
    have he := congrArg (fun t : K => t * 125) h
    simpa only [div_mul_cancel₀ _ h125] using he

theorem twist_iota_on_standard (r i X Y Z : K) (hr : r ^ 2 = 5) (hi : i ^ 2 = -1)
    (hn : X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) (hc : Y ^ 2 * Z = X ^ 3 - 25 * X * Z ^ 2) :
    (Y / (5 * r)) ^ 2 * Z = (X / 5) ^ 3 - (X / 5) * Z ^ 2 ∧
    (i * (Y / (5 * r))) ^ 2 * Z = (-(X / 5)) ^ 3 - (-(X / 5)) * Z ^ 2 := by
  refine ⟨(twist_equation_iff r X Y Z hr).mp hc,?_⟩
  simpa only [neg_div,mul_div_assoc] using
    (twist_equation_iff r (-X) (i*Y) Z hr).mp (iota_projective_smooth i X Y Z hi hn hc).1

theorem twist_dx_normalization (r Y dX : K) (hr : r ^ 2 = 5) (hy : Y ≠ 0) :
    dX / Y = (2 / r) * ((dX / 5) / (2 * (Y / (5*r)))) := by
  have hr0 : r ≠ 0 := by intro h; rw [h] at hr; norm_num at hr
  field_simp
  <;> ring

end Q484.U20Actual
