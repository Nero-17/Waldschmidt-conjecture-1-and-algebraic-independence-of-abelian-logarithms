import Mathlib

namespace Q484.HeightDisk
open PowerSeries

variable {K : Type*} [NormedField K] [CharZero K]

noncomputable def longG₂ (E : WeierstrassCurve K) : K :=
  12 * (E.b₂ / 12)^2 - 2 * E.b₄

noncomputable def longG₃ (E : WeierstrassCurve K) : K :=
  -8 * (E.b₂ / 12)^3 + 2 * (E.b₂ / 12) * E.b₄ - E.b₆

theorem longG₂_eq (E : WeierstrassCurve K) : E.c₄ / 12 = longG₂ E := by
  unfold WeierstrassCurve.c₄ longG₂
  ring

theorem longG₃_eq (E : WeierstrassCurve K) : E.c₆ / 216 = longG₃ E := by
  unfold WeierstrassCurve.c₆ longG₃
  ring

theorem longSquare (E : WeierstrassCurve K) (t A : PowerSeries K)
    (h : A^2 = A^3 + C E.a₁*t*A^2 + C E.a₂*t^2*A^2 + C E.a₃*t^3*A +
      C E.a₄*t^4*A + C E.a₆*t^6) :
    (-2*A + C E.a₁*t*A + C E.a₃*t^3)^2 =
      4*(A + C (E.b₂/12)*t^2)^3 - C (E.c₄/12)*t^4*(A + C (E.b₂/12)*t^2) -
        C (E.c₆/216)*t^6 := by
  have hc : 12 * (E.b₂/12) = E.b₂ := by ring
  have hc' := congrArg (C : K →+* PowerSeries K) hc
  rw [longG₂_eq, longG₃_eq]
  unfold longG₂ longG₃
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] at hc' ⊢
  linear_combination 4 * h - t^2*A^2 * hc'

#print axioms longSquare
end Q484.HeightDisk
