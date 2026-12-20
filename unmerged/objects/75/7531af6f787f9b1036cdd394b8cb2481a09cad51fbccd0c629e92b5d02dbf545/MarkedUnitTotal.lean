import Q484.HeightFull.MarkedUnitWeight

namespace Q484.Height.MarkedUnit
open NumberField Q484.Local Real
variable {F : Type} [Field F]

private theorem modulus_pair (v : AbsoluteValue F ℝ) (y : Fˣ) {D : ℝ}
    (h : |modulus v y| ≤ D) :
    v (y : F) ≤ exp D ∧ v ((y : F)⁻¹) ≤ exp D := by
  have he := modulus_mul v y y⁻¹
  rw [mul_inv_cancel,show modulus v 1 = 0 by simp [modulus]] at he
  have hi : modulus v y⁻¹ ≤ D := by linarith [(abs_le.mp h).1]
  rw [← Units.val_inv_eq_inv_val]
  exact ⟨(log_le_iff_le_exp (v.pos y.ne_zero)).mp (abs_le.mp h).2,
    (log_le_iff_le_exp (v.pos y⁻¹.ne_zero)).mp hi⟩

theorem marked_unit_total [NumberField F] (y : Fˣ)
    (f : FinitePlace F → ℝ) (g : InfinitePlace F → ℝ)
    (l : FinitePlace F → ℝ) (m : InfinitePlace F → ℝ) (H L : ℝ)
    (hf : ∀ v, 0 ≤ f v) (hg : ∀ v, 0 ≤ g v) (hl : ∀ v, 0 ≤ l v) (hm : ∀ v, 0 ≤ m v)
    (hcost : ∀ s, coefficientCost s f g ≤ H) (hextra : ∀ s, coefficientCost s l m ≤ L)
    (fin : ∀ v : FinitePlace F, |modulus v.val y| ≤ 66*f v + 7*l v)
    (arch : ∀ v : InfinitePlace F, |modulus (NumberField.place v.embedding) y| ≤
      66*g v + 7*m v + 9*log (600^3*1200)) :
    jointEnvelope (fun z => (y : F) = z ∨ (y : F)⁻¹ = z)
      (66*H + 7*L + 9*log (600^3*1200)) := by
  have hc : 0 ≤ log (600^3*1200) := log_nonneg (by norm_num)
  refine ⟨fun v => 66*f v + 7*l v,fun v => 66*g v + 7*m v + 9*log (600^3*1200),
    fun v => by linarith [hf v,hl v], fun v => by linarith [hg v,hm v],?_,?_,?_⟩
  · rintro v _ (rfl|rfl)
    · exact (modulus_pair v.val y (fin v)).1
    · exact (modulus_pair v.val y (fin v)).2
  · rintro v _ (rfl|rfl)
    · exact (modulus_pair (NumberField.place v.embedding) y (arch v)).1
    · exact (modulus_pair (NumberField.place v.embedding) y (arch v)).2
  intro s
  have scale (a : ℝ) (p : FinitePlace F → ℝ) (q : InfinitePlace F → ℝ) :
      coefficientCost s (fun v => a*p v) (fun v => a*q v) = a * coefficientCost s p q := by
    simp only [coefficientCost, mul_add, Finset.mul_sum, mul_div_assoc, mul_left_comm a]
  have extra (p : FinitePlace F → ℝ) (q : InfinitePlace F → ℝ) (c : ℝ) :
      coefficientCost s p (fun v => q v + c) = coefficientCost s p q + c := by
    simp only [coefficientCost, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      infinite_weight_normalized, one_mul, add_assoc]
  rw [extra _ (fun v => 66*g v + 7*m v),coefficientCost_add,scale,scale]
  linarith [hcost s,hextra s]

#print axioms marked_unit_total
end Q484.Height.MarkedUnit
