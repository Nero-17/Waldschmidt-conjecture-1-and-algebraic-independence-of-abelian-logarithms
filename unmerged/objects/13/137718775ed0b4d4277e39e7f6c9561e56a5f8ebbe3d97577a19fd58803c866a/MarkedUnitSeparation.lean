import Q484.HeightFull.MarkedCurvePoints

namespace Q484.HeightFull
variable {F : Type} [Field F]

theorem markedUnitSeparation (v : AbsoluteValue F ℝ)
    (ultra : ∀ a b, v (a+b) ≤ max (v a) (v b))
    (B : ℝ) (hB : 1 ≤ B) (x z u g g₃ : F)
    (hu : v u ≤ B) (hg : v g ≤ B) (hc : v g₃ ≤ B)
    (rel : (x*z+u*(x+z)+g)^2 = (x+z+u)*(4*(x*z)*u-g₃)) :
    v x ≤ B ∨ v z ≤ B := by
  by_contra! h
  have hx := h.1
  have hz := h.2
  have hb : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hm : B < max (v x) (v z) := lt_max_of_lt_left hx
  have hd : B * max (v x) (v z) < v (x*z) := by
    rw [map_mul, mul_max_of_nonneg _ _ hb.le]
    exact max_lt (by rw [mul_comm B]; exact mul_lt_mul_of_pos_left hz (hb.trans hx))
      (mul_lt_mul_of_pos_right hx (hb.trans hz))
  have hD : B < v (x*z) :=
    lt_of_le_of_lt (le_mul_of_one_le_right hb.le (hB.trans hm.le)) hd
  have err : v (u*(x+z)+g) < v (x*z) := by
    refine lt_of_le_of_lt (ultra _ _) (max_lt ?_ (hg.trans_lt hD))
    rw [map_mul]
    exact (mul_le_mul hu (ultra _ _) (v.nonneg _) hb.le).trans_lt hd
  have large : v (x*z) ≤ v (x*z+u*(x+z)+g) := by
    rw [add_assoc]
    have p := ultra (x*z+(u*(x+z)+g)) (-(u*(x+z)+g))
    rw [add_neg_cancel_right, map_neg_eq_map] at p
    exact (le_max_iff.mp p).resolve_right (not_le.mpr err)
  have four : v 4 ≤ 1 := by
    have two := ultra 1 1
    norm_num at two
    have t := ultra 2 2
    norm_num at t
    exact t.trans two
  have first : v (x+z+u) ≤ max (v x) (v z) :=
    (ultra _ _).trans (max_le (ultra _ _) (hu.trans hm.le))
  have last : v (4*(x*z)*u-g₃) ≤ v (x*z)*B := by
    rw [sub_eq_add_neg]
    refine (ultra _ _).trans (max_le ?_ ?_)
    · rw [map_mul,map_mul]
      exact mul_le_mul (mul_le_of_le_one_left (v.nonneg _) four) hu (v.nonneg _) (v.nonneg _)
    · rw [map_neg_eq_map]
      exact hc.trans (le_mul_of_one_le_left hb.le (hB.trans hD.le))
  have cmp := pow_le_pow_left₀ (v.nonneg _) large 2
  rw [← map_pow v (x*z+u*(x+z)+g), rel, map_mul v (x+z+u)] at cmp
  have bound := cmp.trans (mul_le_mul first last (v.nonneg _) (hb.trans hm).le)
  exact (not_lt.mpr bound) (by
    rw [sq, show max (v x) (v z) * (v (x*z)*B) = B * max (v x) (v z) * v (x*z) by ring]
    exact mul_lt_mul_of_pos_right hd (hb.trans hD))

#print axioms markedUnitSeparation


open WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 1000000
theorem markedChordRelation [CharZero F] {g₂ g₃ x u y t : F}
    (h : (markedShort g₂ g₃).Nonsingular x y)
    (k : (markedShort g₂ g₃).Nonsingular u t) (hx : x ≠ u) :
    let z := markedX (Point.some _ _ h + Point.some _ _ k)
    (x*z+u*(x+z)+g₂/4)^2 = (x+z+u)*(4*(x*z)*u-g₃) := by
  intro z
  let m := (y-t)/(x-u)
  have hm : m*(x-u) = y-t := div_mul_cancel₀ _ (sub_ne_zero.mpr hx)
  have hz : m^2 = x+u+z := markedChord h k hx
  have hh := (equation_iff _ _).mp h.1
  have hk := (equation_iff _ _).mp k.1
  simp only [markedShort] at hh hk
  have hd : x^2+x*u+u^2-g₂/4 = m*(y+t) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hx)
    linear_combination -hh + hk - (y+t)*hm
  have hp : x*z+u*(x+z)+g₂/4 = -2*m*(y-m*x) := by
    linear_combination -hd - m*hm - (x+u)*hz
  have hq : 4*(x*z)*u-g₃ = 4*(y-m*x)^2 := by
    linear_combination -4*hh + 4*x*hp + 4*x^2*hz
  rw [hp,hq,show x+z+u = m^2 by rw [hz]; ring]
  ring

theorem markedPointSeparation [CharZero F] {g₂ g₃ : F}
    (v : AbsoluteValue F ℝ) (ultra : ∀ a b, v (a+b) ≤ max (v a) (v b))
    (B : ℝ) (hB : 1 ≤ B) (hg : v (g₂/4) ≤ B) (hc : v g₃ ≤ B)
    (P D : (markedShort g₂ g₃).Point) (hne : D ≠ 0) (hu : v (markedX D) ≤ B) :
    v (markedX P) ≤ B ∨ v (markedX (P+D)) ≤ B := by
  cases D with
  | zero => exact (hne rfl).elim
  | some u t k =>
    cases P with
    | zero => exact Or.inl (by simp [markedX]; linarith)
    | some x y h =>
      by_cases hx : x = u
      · subst x; exact Or.inl hu
      exact markedUnitSeparation v ultra B hB x _ u _ _ hu hg hc (markedChordRelation h k hx)

#print axioms markedChordRelation
#print axioms markedPointSeparation
end Q484.HeightFull

