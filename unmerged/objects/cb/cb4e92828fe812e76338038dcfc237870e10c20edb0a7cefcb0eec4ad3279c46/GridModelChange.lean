import Mathlib
namespace Q484.Height
open WeierstrassCurve.Affine
variable {K : Type} [Field K] [CharZero K] [DecidableEq K]
    (E D : WeierstrassCurve.Affine K) [E.IsElliptic] [D.IsElliptic]
    (h1 : D.a₁ = 0) (h2 : D.a₂ = 0) (h3 : D.a₃ = 0)
    (h4 : D.a₄ = -E.c₄/48) (h6 : D.a₆ = -E.c₆/864)
set_option maxHeartbeats 2200000
include h1 h2 h3 h4 h6 in
theorem gridModelNS (x y : K) :
    E.Nonsingular x y ↔ D.Nonsingular (x+E.b₂/12) (y+(E.a₁*x+E.a₃)/2) := by
  rw [← equation_iff_nonsingular,← equation_iff_nonsingular,equation_iff,equation_iff,
    h1,h2,h3,h4,h6]
  simp only [WeierstrassCurve.c₄,WeierstrassCurve.c₆,WeierstrassCurve.b₂,
    WeierstrassCurve.b₄,WeierstrassCurve.b₆]
  constructor <;> intro h <;> linear_combination h
include h1 h3 in
theorem gridModelOpp (x y u v : K) :
    (x = u ∧ y = E.negY u v) ↔ (x+E.b₂/12 = u+E.b₂/12 ∧
      y+(E.a₁*x+E.a₃)/2 = D.negY (u+E.b₂/12) (v+(E.a₁*u+E.a₃)/2)) := by
  rw [add_left_inj,negY,negY,h1,h3]
  constructor <;> rintro ⟨rfl,h⟩ <;> refine ⟨rfl,?_⟩ <;> linear_combination h
include h1 h2 h3 h4 in
theorem gridModelSlope (x y u v : K) (same : x = u → y = v) (hn : ¬ (x = u ∧ y = E.negY u v)) :
    D.slope (x+E.b₂/12) (u+E.b₂/12) (y+(E.a₁*x+E.a₃)/2) (v+(E.a₁*u+E.a₃)/2) =
      E.slope x u y v + E.a₁/2 := by
  have nn := mt (gridModelOpp E D h1 h3 x y u v).mpr hn
  by_cases hx : x=u
  · subst u
    have ne := fun h => hn ⟨rfl,h⟩
    have ne' := fun h => nn ⟨rfl,h⟩
    rw [slope_of_Y_ne rfl ne',slope_of_Y_ne rfl ne]
    have hd : y - E.negY x y ≠ 0 := by
      intro e
      have he := sub_eq_zero.mp e
      exact ne (by rwa [← same rfl])
    have den : y+(E.a₁*x+E.a₃)/2 - D.negY (x+E.b₂/12) (y+(E.a₁*x+E.a₃)/2) = y - E.negY x y := by
      rw [negY,negY,h1,h3]
      ring
    rw [den,h1,h2,h4,div_eq_iff hd]
    simp only [WeierstrassCurve.c₄,WeierstrassCurve.b₂,WeierstrassCurve.b₄]
    rw [add_mul (_ / _) (_ / _) (y - E.negY x y),div_mul_cancel₀ _ hd,negY]
    ring
  · rw [slope_of_X_ne (fun h => hx (add_right_cancel h)),slope_of_X_ne hx,
      add_sub_add_right_eq_sub]
    have h := sub_ne_zero.mpr hx
    field_simp
    ring
end Q484.Height


