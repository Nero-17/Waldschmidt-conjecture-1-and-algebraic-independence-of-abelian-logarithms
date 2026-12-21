import Q484.Unnumbered.DifferentialN6
namespace Q484.Unnumbered

variable {k F : Type*} [Field k] [Field F] [CharZero F] [Algebra k F]

/-- In the function field the invariant form differs from dt by a unit
on the Y-chart near the origin. -/
theorem cubic_dx_parameter (D : Derivation k F F) (t w x y : F)
    (hw : w = t^3 - t*w^2) (hx : x*w = t) (hy : y*w = -1) :
    D t = (1 + 2*t*w) * (D x / (2*y)) := by
  have hn : w ≠ 0 := by intro e; simp [e] at hy
  have yn : y ≠ 0 := by intro e; simp [e] at hy
  have dw := congrArg D hw
  have dx := congrArg D hx
  simp only [pow_succ, pow_zero, one_mul, map_sub, Derivation.leibniz, smul_eq_mul] at dw dx
  have eq : 2 * w * D t + (1 + 2*t*w) * (w^2 * D x) = 0 := by
    rw [show w^2 * D x = w * D t - t * D w by
      linear_combination w * dx - D w * hx]
    linear_combination -t * dw + 3 * D t * hw
  rw [← mul_div_assoc]
  apply (eq_div_iff (mul_ne_zero (by norm_num : (2:F) ≠ 0) yn)).mpr
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  linear_combination 2 * w * D t * hy - eq

theorem cubic_twisted_dx_parameter (D : Derivation k F F) (t w x y r : F)
    (hw : w = t^3 - t*w^2) (hx : (x/5)*w = t) (hy : (y/(5*r))*w = -1) :
    D t = (1 + 2*t*w) * (r/2 * (D x / y)) := by
  rw [cubic_dx_parameter D t w (x/5) (y/(5*r)) hw hx hy]
  have h : (y/(5*r))⁻¹ * D (x/5) = r * (y⁻¹ * D x) :=
    twist_pullback D.toLinearMap.toAddMonoidHom x y r
  rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv (D x) y, div_eq_mul_inv r 2]
  linear_combination (2:F)⁻¹ * (1 + 2*t*w) * h

/-- The resulting functional on a local derivation has a regular value
at the origin, where it agrees with the parameter differential. -/
theorem cubic_twisted_dx_origin {R : Type*} [CommRing R] [Algebra k R]
    (ι : R →+* F) (ε : R →+* k) (D : Derivation k F F) (d : Derivation k R R)
    (t w : R) (x y r : F) (ht : ε t = 0) (hu : IsUnit (1 + 2*t*w))
    (hw : ι w = (ι t)^3 - ι t*(ι w)^2) (hx : (x/5)*ι w = ι t)
    (hy : (y/(5*r))*ι w = -1) (hd : D (ι t) = ι (d t)) :
    ∃ a : R, ι a = r/2 * (D x / y) ∧ ε a = ε (d t) := by
  obtain ⟨u,hu⟩ := hu
  have h := cubic_twisted_dx_parameter D (ι t) (ι w) x y r hw hx hy
  rw [hd] at h
  refine ⟨(↑u⁻¹ : R) * d t, ?_, ?_⟩
  · rw [map_mul, h, ← mul_assoc]
    have he : ι (u : R) = 1 + 2*ι t*ι w := by
      rw [hu, show (2 : R) = 1 + 1 from one_add_one_eq_two.symm,
        show (2 : F) = 1 + 1 from one_add_one_eq_two.symm]
      simp only [map_add, map_mul, map_one]
    rw [← he, ← map_mul, Units.inv_mul, map_one, one_mul]
  · have he : ε (u : R) = 1 := by rw [hu]; simp [ht]
    have hi := congrArg ε (Units.inv_mul u)
    rw [map_mul, he, mul_one, map_one] at hi
    rw [map_mul, hi, one_mul]

#print axioms cubic_twisted_dx_origin
end Q484.Unnumbered
