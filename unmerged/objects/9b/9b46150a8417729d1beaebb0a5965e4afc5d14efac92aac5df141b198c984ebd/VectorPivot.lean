import Q484.AddChange.Cost
namespace Q484.Height
open Q484.AddChange NumberField
variable {F : Type} [Field F] [NumberField F]
set_option maxHeartbeats 1200000

private theorem pivotBound (v : AbsoluteValue F ℝ)
    {a₁ a₂ a₃ a₄ a₆ x y : F} {C L : ℝ}
    (hP : y^2+a₁*x*y+a₃*y=x^3+a₂*x^2+a₄*x+a₆)
    (hc : 0 ≤ C) (hl : 0 ≤ L)
    (h₁ : v a₁ ≤ Real.exp C) (h₂ : v a₂ ≤ Real.exp C) (h₃ : v a₃ ≤ Real.exp C)
    (h₄ : v a₄ ≤ Real.exp C) (h₆ : v a₆ ≤ Real.exp C) (hx : v x ≤ Real.exp L)
    (d : ℝ) (hd : 0 ≤ d)
    (sum : ∀ (a b c f g h : F) (r : ℝ), v a ≤ r → v b ≤ r → v c ≤ r → v f ≤ r →
      v g ≤ r → v h ≤ r → v (a+b+c+f+g+h) ≤ Real.exp d*r) :
    v y ≤ Real.exp (3*L+2*C+d) := by
  by_contra! hy
  have hy₁ : 1 ≤ v y := (Real.one_le_exp (by linarith : 0 ≤ 3*L+2*C+d)).trans hy.le
  have hy₀ := zero_lt_one.trans_le hy₁
  have hX := v.nonneg x
  have big (a : ℝ) (ha : a ≤ 3*L+2*C) : Real.exp a ≤ Real.exp (3*L+2*C)*v y :=
    (Real.exp_le_exp.mpr ha).trans (le_mul_of_one_le_right (Real.exp_pos _).le hy₁)
  have eq : y^2 = x^3+a₂*x^2+a₄*x+a₆+ -(a₁*x*y)+ -(a₃*y) := by linear_combination hP
  have ub : v y ^ 2 ≤ Real.exp d * (Real.exp (3*L+2*C) * v y) := by
    rw [← map_pow,eq]
    apply sum
    · rw [map_pow]
      refine (pow_le_pow_left₀ hX hx 3).trans ?_
      rw [← Real.exp_nat_mul]
      apply big
      norm_num
      linarith
    · rw [map_mul,map_pow]
      refine (mul_le_mul h₂ (pow_le_pow_left₀ hX hx 2) (sq_nonneg _) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_nat_mul,← Real.exp_add]
      apply big
      norm_num
      linarith
    · rw [map_mul]
      refine (mul_le_mul h₄ hx hX (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      exact big _ (by linarith)
    · exact h₆.trans (big _ (by linarith))
    · rw [map_neg_eq_map,map_mul,map_mul]
      apply mul_le_mul_of_nonneg_right _ hy₀.le
      refine (mul_le_mul h₁ hx hX (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    · rw [map_neg_eq_map,map_mul]
      exact mul_le_mul_of_nonneg_right (h₃.trans (Real.exp_le_exp.mpr (by linarith))) hy₀.le
  rw [add_comm,Real.exp_add] at hy
  rw [sq,← mul_assoc] at ub
  exact (not_le.mpr (mul_lt_mul_of_pos_right hy hy₀)) ub

theorem vectorPivot (v : AbsoluteValue F ℝ)
    {a₁ a₂ a₃ a₄ a₆ x y : F} {C L : ℝ}
    (hP : y^2+a₁*x*y+a₃*y=x^3+a₂*x^2+a₄*x+a₆)
    (hc : 0 ≤ C) (hl : 0 ≤ L)
    (h₁ : v a₁ ≤ Real.exp C) (h₂ : v a₂ ≤ Real.exp C) (h₃ : v a₃ ≤ Real.exp C)
    (h₄ : v a₄ ≤ Real.exp C) (h₆ : v a₆ ≤ Real.exp C) (hx : v x ≤ Real.exp L) :
    v y ≤ Real.exp (3*L+2*C+4) := by
  refine pivotBound v hP hc hl h₁ h₂ h₃ h₄ h₆ hx 4 (by norm_num) ?_
  intro a b c f g h r ha hb hc' hf hg hh
  have he : 6 ≤ Real.exp 4 := by
    rw [show (4:ℝ) = 2+2 by norm_num,Real.exp_add]
    nlinarith [Real.add_one_le_exp 2]
  have hs := mul_le_mul_of_nonneg_right he ((v.nonneg a).trans ha)
  linarith [v.add_le a b, v.add_le (a+b) c, v.add_le (a+b+c) f,
    v.add_le (a+b+c+f) g, v.add_le (a+b+c+f+g) h]

theorem vectorPivotFinite (v : FinitePlace F)
    {a₁ a₂ a₃ a₄ a₆ x y : F} {C L : ℝ}
    (hP : y^2+a₁*x*y+a₃*y=x^3+a₂*x^2+a₄*x+a₆)
    (hc : 0 ≤ C) (hl : 0 ≤ L)
    (h₁ : v a₁ ≤ Real.exp C) (h₂ : v a₂ ≤ Real.exp C) (h₃ : v a₃ ≤ Real.exp C)
    (h₄ : v a₄ ≤ Real.exp C) (h₆ : v a₆ ≤ Real.exp C) (hx : v x ≤ Real.exp L) :
    v y ≤ Real.exp (3*L+2*C) := by
  rw [← add_zero (3*L+2*C)]
  refine pivotBound v.1 hP hc hl h₁ h₂ h₃ h₄ h₆ hx 0 le_rfl ?_
  intro a b c f g h r ha hb hc' hf hg hh
  rw [Real.exp_zero,one_mul]
  have add (x y : F) (hu : v x ≤ r) (hv : v y ≤ r) : v (x+y) ≤ r :=
    (v.add_le x y).trans (max_le hu hv)
  exact add _ _ (add _ _ (add _ _ (add _ _ (add _ _ ha hb) hc') hf) hg) hh

private theorem tripleSize (v : AbsoluteValue F ℝ) {x y : F} {H : ℝ}
    (hH : 0 ≤ H) (hx : v x ≤ Real.exp H) (hy : v y ≤ Real.exp H)
    (z : Fin 3 → F) (hz : ∀ i, z i = x ∨ z i = y ∨ z i = 1) :
    logSize z v ≤ H := by
  apply (Real.log_le_iff_le_exp (zero_lt_one.trans_le (one_le_size z v))).mpr
  have h1 : v 1 ≤ Real.exp H := (map_one v).le.trans (Real.one_le_exp hH)
  apply ciSup_le
  rintro (_|i)
  · exact h1
  · change v (z i) ≤ _
    rcases hz i with h|h|h <;> rw [h] <;> assumption

theorem vectorPivotLog (v : AbsoluteValue F ℝ)
    {a₁ a₂ a₃ a₄ a₆ x y : F} {C L : ℝ}
    (hP : y^2+a₁*x*y+a₃*y=x^3+a₂*x^2+a₄*x+a₆)
    (hc : 0 ≤ C) (hl : 0 ≤ L)
    (h₁ : v a₁ ≤ Real.exp C) (h₂ : v a₂ ≤ Real.exp C) (h₃ : v a₃ ≤ Real.exp C)
    (h₄ : v a₄ ≤ Real.exp C) (h₆ : v a₆ ≤ Real.exp C) (hx : v x ≤ Real.exp L)
    (z : Fin 3 → F) (hz : ∀ i, z i = x ∨ z i = y ∨ z i = 1) :
    logSize z v ≤ 3*L+2*C+4 :=
  tripleSize v (by linarith) (hx.trans (Real.exp_le_exp.mpr (by linarith)))
    (vectorPivot v hP hc hl h₁ h₂ h₃ h₄ h₆ hx) z hz

theorem vectorPivotLogFinite (v : FinitePlace F)
    {a₁ a₂ a₃ a₄ a₆ x y : F} {C L : ℝ}
    (hP : y^2+a₁*x*y+a₃*y=x^3+a₂*x^2+a₄*x+a₆)
    (hc : 0 ≤ C) (hl : 0 ≤ L)
    (h₁ : v a₁ ≤ Real.exp C) (h₂ : v a₂ ≤ Real.exp C) (h₃ : v a₃ ≤ Real.exp C)
    (h₄ : v a₄ ≤ Real.exp C) (h₆ : v a₆ ≤ Real.exp C) (hx : v x ≤ Real.exp L)
    (z : Fin 3 → F) (hz : ∀ i, z i = x ∨ z i = y ∨ z i = 1) :
    logSize z v.1 ≤ 3*L+2*C :=
  tripleSize v.1 (by linarith) (hx.trans (Real.exp_le_exp.mpr (by linarith)))
    (vectorPivotFinite v hP hc hl h₁ h₂ h₃ h₄ h₆ hx) z hz

#print axioms vectorPivotLog
#print axioms vectorPivotLogFinite
end Q484.Height
