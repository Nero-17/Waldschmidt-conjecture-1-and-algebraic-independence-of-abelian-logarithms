import Q484.HeightFull.MarkedRatioPlace

namespace Q484.HeightFull
open Q484.Height.MarkedProjection
set_option maxHeartbeats 2300000

variable {F : Type} [Field F]

private theorem sumThreeBudget (v : AbsoluteValue F ℝ) (B : ℝ) (hB : 1 ≤ B)
    (hs : ∀ a b, v (a+b) ≤ B * max (v a) (v b)) (x y z : F)
    (n : ℕ) (hx : v x ≤ B^n) (hy : v y ≤ B^n) (hz : v z ≤ B^n) :
    v (x+y+z) ≤ B^(n+2) := by
  have hb := zero_le_one.trans hB
  have step : v (x+y) ≤ B^(n+1) := by
    rw [pow_succ']
    exact (hs x y).trans (mul_le_mul_of_nonneg_left (max_le hx hy) hb)
  rw [show n+2 = n+1+1 by omega,pow_succ']
  exact (hs _ _).trans (mul_le_mul_of_nonneg_left
    (max_le step (hz.trans (pow_le_pow_right₀ hB (by omega)))) hb)

theorem markedCurveOrdinate (v : AbsoluteValue F ℝ) (B : ℝ) (hB : 1 ≤ B)
    (hs : ∀ a b, v (a+b) ≤ B * max (v a) (v b))
    (x y g₂ g₃ : F) (eq : y^2 = 4*x^3-g₂*x-g₃)
    (hx : v x ≤ B) (h₄ : v 4 ≤ B) (h₂ : v g₂ ≤ B) (h₃ : v g₃ ≤ B) :
    v y ≤ B^3 := by
  have hb := zero_le_one.trans hB
  apply le_of_sq_le_sq _ (by positivity)
  rw [← map_pow,eq, ← pow_mul,sub_eq_add_neg,sub_eq_add_neg]
  refine sumThreeBudget v B hB hs _ _ _ 4 ?_ ?_ ?_
  · rw [map_mul,map_pow]
    exact (mul_le_mul h₄ (pow_le_pow_left₀ (v.nonneg x) hx 3)
      (pow_nonneg (v.nonneg x) _) hb).trans_eq (by ring)
  · rw [map_neg_eq_map,map_mul]
    exact (mul_le_mul h₂ hx (v.nonneg x) hb).trans
      ((sq B).symm.le.trans (pow_le_pow_right₀ hB (by decide)))
  · rw [map_neg_eq_map]
    exact h₃.trans (le_self_pow₀ hB (by decide))

theorem markedCurveInverse (v : AbsoluteValue F ℝ) (B : ℝ) (hB : 1 ≤ B)
    (hs : ∀ a b, v (a+b) ≤ B * max (v a) (v b))
    (x y u t xp xm : F) (hne : t ≠ 0)
    (plus : ((y-t)/(2*(x-u)))^2 = x+u+xp)
    (minus : ((y+t)/(2*(x-u)))^2 = x+u+xm)
    (hx : v x ≤ B) (hu : v u ≤ B) (ht : v t⁻¹ ≤ B) (hp : v xp ≤ B) (hm : v xm ≤ B)
    (two : (2:F) ≠ 0) : v (x-u)⁻¹ ≤ B^4 := by
  have hb := zero_le_one.trans hB
  have slope (a z : F) (eq : a^2 = x+u+z) (hz : v z ≤ B) : v a ≤ B^2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← map_pow,eq,← pow_mul]
    refine (sumThreeBudget v B hB hs x u z 1 (by simpa using hx) (by simpa using hu) (by simpa using hz)).trans ?_
    exact pow_le_pow_right₀ hB (by decide)
  have h₁ := slope _ _ plus hp
  have h₂ := slope _ _ minus hm
  by_cases h : x-u = 0
  · rw [h,inv_zero,map_zero]; positivity
  have he : (x-u)⁻¹ = ((y+t)/(2*(x-u)) + -((y-t)/(2*(x-u)))) * t⁻¹ := by
    field_simp
    <;> ring
  rw [he,map_mul]
  have h₃ := hs ((y+t)/(2*(x-u))) (-((y-t)/(2*(x-u))))
  rw [map_neg_eq_map] at h₃
  exact (mul_le_mul (h₃.trans (mul_le_mul_of_nonneg_left (max_le h₂ h₁) hb)) ht
    (v.nonneg _) (by positivity)).trans_eq (by ring)

#print axioms markedCurveOrdinate
#print axioms markedCurveInverse
end Q484.HeightFull
