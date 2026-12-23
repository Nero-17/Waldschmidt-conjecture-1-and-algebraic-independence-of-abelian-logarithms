import Q484Recovery147Cond
import N17HPInnerExpWitness

namespace Q484.Native1421
open PowerSeries Finset
noncomputable section
variable {K : Type} [Field K] [CharZero K]

private theorem n17TranslationExpData {A : PowerSeries K} (ha : constantCoeff A = 0) :
    constantCoeff (n17Exp A) = 1 ∧
    PowerSeries.derivative (n17Exp A) = PowerSeries.derivative A * n17Exp A := by
  unfold n17Exp
  constructor
  · rw [constantCoeff_eq,constantCoeff_subst_of_constantCoeff_zero ha,constantCoeff_exp,map_one]
  · rw [derivative_subst (HasSubst.of_constantCoeff_zero' ha),derivative_exp,mul_comm]

private theorem n17TranslationRec {A B : PowerSeries K}
    (ha : constantCoeff A = 0) (hb : constantCoeff B = 0) :
    constantCoeff (n17Exp A * n17Exp B) = 1 ∧
    n17Rec (A + B) (n17Exp A * n17Exp B) := by
  obtain ⟨a0,da⟩ := n17TranslationExpData ha
  obtain ⟨b0,db⟩ := n17TranslationExpData hb
  have diff : PowerSeries.derivative (n17Exp A * n17Exp B) =
      PowerSeries.derivative (A + B) * (n17Exp A * n17Exp B) := by
    simp only [Derivation.leibniz,smul_eq_mul,map_add,da,db]
    ring
  constructor
  · rw [map_mul,a0,b0,one_mul]
  intro n
  rw [mul_comm,← coeff_derivative,diff,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro i _
  rw [coeff_derivative,mul_comm (coeff (i+1) (A+B))]

/-- Q484Recovery147, TeX 1944–1957, the translation step in the second
argument of hp-series. At the torsion chart call, specialize x to its
actual (X,Y,b) values and t to its vertical displacement. These two
parameters must then be replaced by the chart evaluation and displacement
from the recovered geometric statement. The order ≥ 2 call uses
recovery147Shift_value on the hpInner146 coefficients. The final equality
retains the original scalar factor s(exp_E q)/σ(q) for that call. -/
theorem n17HPInnerTranslation (g₂ : K) (x : Fin 3 → K) (t : K) :
    let x' := fun i : Fin 3 => if i = 2 then x i + t else x i
    x' 0 = x 0 ∧ x' 1 = x 1 ∧ x' 2 = x 2 + t ∧
    n17Inner g₂ x' = n17Inner g₂ x - C t * X ∧
    n17Exp (n17Inner g₂ x') = n17Exp (n17Inner g₂ x) * n17Exp (-(C t * X)) ∧
    ∀ S : PowerSeries K, S * n17Exp (n17Inner g₂ x') =
      (S * n17Exp (n17Inner g₂ x)) * n17Exp (-(C t * X)) := by
  intro x'
  have shift : n17Inner g₂ x' = n17Inner g₂ x - C t * X := by
    ext n
    rw [map_sub,coeff_C_mul,coeff_X]
    simp only [n17Inner,coeff_mk]
    match n with
    | 0 => simp [hpInner146]
    | 1 =>
      simp [hpInner146,x']
      <;> ring
    | n+2 =>
      have hn : n+2 ≠ 1 := by omega
      simp only [hpInner146,MvPolynomial.smul_eq_C_mul,map_mul,MvPolynomial.eval_C,
        map_neg,if_neg hn,mul_zero,sub_zero]
      rw [show MvPolynomial.eval x' (hpXDeriv g₂ n) =
        MvPolynomial.eval x (hpXDeriv g₂ n) from recovery147Shift_value g₂ t x n]
  have ha : constantCoeff (n17Inner g₂ x) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply,n17Inner,coeff_mk,hpInner146,map_zero]
  have hb : constantCoeff (-(C t * X) : PowerSeries K) = 0 := by simp
  obtain ⟨h0,recurrence⟩ := n17TranslationRec ha hb
  have hsum : n17Inner g₂ x + -(C t * X) = n17Inner g₂ x' :=
    (sub_eq_add_neg _ _).symm.trans shift.symm
  rw [hsum] at recurrence
  obtain ⟨E,eq,_,_,unique,_⟩ :=
    n17HPInnerExpWitness g₂ x' (1 : PowerSeries K) (map_one _)
  have factor : n17Exp (n17Inner g₂ x') =
      n17Exp (n17Inner g₂ x) * n17Exp (-(C t * X)) :=
    eq.symm.trans (unique _ h0 recurrence).symm
  refine ⟨by simp [x'],by simp [x'],by simp [x'],shift,factor,?_⟩
  intro S
  rw [factor,mul_assoc]

#print axioms n17HPInnerTranslation
end
end Q484.Native1421
