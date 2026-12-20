import Q484.HeightFull.ChosenManyActualMap
import Q484.HeightFull.ChosenActualMap
namespace Q484.Signed.Direct
open Q484.HeightGrid MvPolynomial
variable {I J F K : Type} [Field F] [NormedField K] {d : ℕ}
set_option maxHeartbeats 900000
noncomputable section

private inductive AxisExpr (i : I) : MvPolynomial (ChosenGenerator I J) F → Prop
 | const (a : F) : AxisExpr i (C a)
 | b : AxisExpr i (X (directPsiAxis i 0))
 | x : AxisExpr i (X (directPsiAxis i 1))
 | y : AxisExpr i (X (directPsiAxis i 2))
 | add {a b} : AxisExpr i a → AxisExpr i b → AxisExpr i (a+b)
 | sub {a b} : AxisExpr i a → AxisExpr i b → AxisExpr i (a-b)
 | mul {a b} : AxisExpr i a → AxisExpr i b → AxisExpr i (a*b)

private theorem AxisExpr.dz (g₂ : F) {i : I} {a : MvPolynomial (ChosenGenerator I J) F}
    (h : AxisExpr i a) : AxisExpr i (directPsiDz g₂ i a) := by
  classical
  induction h with
  | const a =>
    rw [show directPsiDz (J:=J) g₂ i (C a) = 0 from (directPsiDz g₂ i).map_algebraMap a,← map_zero C]
    exact .const _
  | b => simpa [directPsiDz,directPsiAxis,pderiv_X,smul_eq_mul,map_ofNat] using
      (AxisExpr.x (F:=F) (J:=J) (i:=i))
  | x => simpa [directPsiDz,directPsiAxis,pderiv_X,smul_eq_mul,map_ofNat] using
      (AxisExpr.y (F:=F) (J:=J) (i:=i))
  | y =>
    simpa [directPsiDz,directPsiAxis,pderiv_X,smul_eq_mul,map_ofNat] using
      (AxisExpr.sub (i:=i) (J:=J) (AxisExpr.mul (.const (6:F)) (.mul .x .x)) (.const (g₂/2)))
  | add _ _ ha hb => rw [map_add]; exact .add ha hb
  | sub _ _ ha hb => rw [map_sub]; exact .sub ha hb
  | mul a b ha hb => rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]; exact .add (.mul a hb) (.mul b ha)

open Q484.Crystal
variable [CharZero K] (x : ChosenGenerator I J → F) (σ : F →+* K) (n : ℕ)
    (g₂ : PsiAxis I → F) (u : Fin d → Col I J → K) (z : MarkParam I J → K) (c : I → F)

theorem chosenManyShiftMap (i : I) (r : Fin 3) :
    PowerSeries.map (chosenManyActualMap x σ n g₂ u z c) (directPsiShift n (g₂ (.inl i)) i r) =
    PowerSeries.map (chosenActualMap x σ n (g₂ (.inl i)) u z c) (directPsiShift n (g₂ (.inl i)) i r) := by
  ext1 h
  have he (p : MvPolynomial (ChosenGenerator I J) F) (ha : AxisExpr i p) :
      chosenManyActualMap x σ n g₂ u z c (C p) =
      chosenActualMap x σ n (g₂ (.inl i)) u z c (C p) := by
    induction ha with
    | const a => rw [chosenManyActualMap_C,chosenActualMap_C]
    | b | x | y => rw [chosenManyActualMap_X,chosenActualMap_X]; rfl
    | add _ _ ha hb => rw [map_add,map_add,map_add,ha,hb]
    | sub _ _ ha hb => rw [map_sub,map_sub,map_sub,ha,hb]
    | mul _ _ ha hb => rw [map_mul,map_mul,map_mul,ha,hb]
  have hd : AxisExpr i (directPsiDeriv (J:=J) (g₂ (.inl i)) i r h) := by
    unfold directPsiDeriv
    induction h with
    | zero => fin_cases r
              · exact .b
              · exact .x
              · exact .y
    | succ h ih => rw [Function.iterate_succ_apply']; exact ih.dz _
  have hs : chosenManyActualMap x σ n g₂ u z c (C (X (.inl ()))) =
      chosenActualMap x σ n (g₂ (.inl i)) u z c (C (X (.inl ()))) := by
    rw [chosenManyActualMap_X,chosenActualMap_X]; rfl
  rw [PowerSeries.coeff_map,PowerSeries.coeff_map,directPsiShift,PowerSeries.coeff_mk]
  split <;> simp only [map_add,map_mul,map_pow,map_zero,chosenManyActualMap_C,
    chosenActualMap_C,he _ hd,hs,chosenManyActualMap_log,chosenActualMap_log]

#print axioms chosenManyShiftMap
end
end Q484.Signed.Direct
