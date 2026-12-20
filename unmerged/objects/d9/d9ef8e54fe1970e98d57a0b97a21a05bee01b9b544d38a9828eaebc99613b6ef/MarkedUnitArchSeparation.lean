import Q484.HeightFull.MarkedUnitSeparation

namespace Q484.HeightFull
open WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 1200000
variable {F : Type} [Field F]

theorem markedUnitArchSeparation (v : AbsoluteValue F ℝ)
    (B : ℝ) (hB : 1 ≤ B) (x z u g g₃ : F)
    (hu : v u ≤ B) (hg : v g ≤ B) (hc : v g₃ ≤ B)
    (rel : (x*z+u*(x+z)+g)^2 = (x+z+u)*(4*(x*z)*u-g₃)) :
    v x ≤ 100*B ∨ v z ≤ 100*B := by
  by_contra! h
  have hb : 0 < B := by linarith
  let M := max (v x) (v z)
  have mx : v x ≤ M := le_max_left _ _
  have mz : v z ≤ M := le_max_right _ _
  have bm : B ≤ M := by linarith [h.1]
  have hm : 1 ≤ M := hB.trans bm
  have hd : 100 * B * M < v (x*z) := by
    unfold M
    rw [map_mul, mul_max_of_nonneg _ _ (by positivity : 0 ≤ 100*B)]
    exact max_lt (by rw [mul_comm (100*B)]; exact mul_lt_mul_of_pos_left h.2 (by linarith [h.1]))
      (mul_lt_mul_of_pos_right h.1 (by linarith [h.2]))
  have hbm : B ≤ B*M := le_mul_of_one_le_right hb.le hm
  have hD : 1 ≤ v (x*z) := by linarith
  have su : v (x+z) ≤ 2*M := by linarith [v.add_le x z]
  have err : v (u*(x+z)+g) ≤ 3*(B*M) := by
    have step := v.add_le (u*(x+z)) g
    rw [map_mul] at step
    linarith only [step, mul_le_mul hu su (v.nonneg _) hb.le,hg,hbm]
  have large : v (x*z)/2 ≤ v (x*z+u*(x+z)+g) := by
    rw [add_assoc]
    have p := v.add_le (x*z+(u*(x+z)+g)) (-(u*(x+z)+g))
    rw [add_neg_cancel_right, map_neg_eq_map] at p
    linarith
  have four : v 4 ≤ 4 := by
    have two := v.add_le 1 1
    norm_num at two
    have t := v.add_le 2 2
    norm_num at t
    linarith
  have first : v (x+z+u) ≤ 3*M := by linarith [v.add_le (x+z) u]
  have last : v (4*(x*z)*u-g₃) ≤ 5*(v (x*z)*B) := by
    rw [sub_eq_add_neg]
    have p := v.add_le (4*(x*z)*u) (-g₃)
    rw [map_neg_eq_map,map_mul,map_mul] at p
    have q := mul_le_mul (mul_le_mul_of_nonneg_right four (v.nonneg (x*z))) hu
      (v.nonneg _) (by have := v.nonneg (x*z); positivity)
    linarith only [p,q,hc,le_mul_of_one_le_left hb.le hD]
  have cmp := pow_le_pow_left₀ (by linarith : 0 ≤ v (x*z)/2) large 2
  rw [← map_pow v (x*z+u*(x+z)+g), rel, map_mul v (x+z+u)] at cmp
  have bound := cmp.trans (mul_le_mul first last (v.nonneg _) (by linarith))
  have lt := mul_lt_mul_of_pos_right hd (by linarith : 0 < v (x*z))
  linarith only [bound,lt,sq_nonneg (v (x*z))]

theorem markedPointArchSeparation [CharZero F] {g₂ g₃ : F}
    (v : AbsoluteValue F ℝ) (B : ℝ) (hB : 1 ≤ B) (hg : v (g₂/4) ≤ B) (hc : v g₃ ≤ B)
    (P D : (markedShort g₂ g₃).Point) (hne : D ≠ 0) (hu : v (markedX D) ≤ B) :
    v (markedX P) ≤ 100*B ∨ v (markedX (P+D)) ≤ 100*B := by
  cases D with
  | zero => exact (hne rfl).elim
  | some u t k =>
    cases P with
    | zero => exact Or.inl (by simp [markedX]; linarith)
    | some x y h =>
      by_cases hx : x = u
      · subst x; exact Or.inl (hu.trans (by linarith))
      exact markedUnitArchSeparation v B hB x _ u _ _ hu hg hc (markedChordRelation h k hx)

#print axioms markedPointArchSeparation
end Q484.HeightFull
