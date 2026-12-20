import Q484.SignedFull.DirectPsiShift
namespace Q484.Signed.Direct
open Q484.HeightGrid MvPolynomial
variable {I J F K : Type} [Field F] [NormedField K] {d : ℕ}
set_option maxHeartbeats 900000
noncomputable section

private inductive ShiftXY (i : I) : MvPolynomial (ChosenGenerator I J) F → Prop
 | const (a : F) : ShiftXY i (C a)
 | x : ShiftXY i (X (directPsiAxis i 1))
 | y : ShiftXY i (X (directPsiAxis i 2))
 | add {a b} : ShiftXY i a → ShiftXY i b → ShiftXY i (a+b)
 | sub {a b} : ShiftXY i a → ShiftXY i b → ShiftXY i (a-b)
 | mul {a b} : ShiftXY i a → ShiftXY i b → ShiftXY i (a*b)

private theorem ShiftXY.dz (g₂ : F) {i : I} {a : MvPolynomial (ChosenGenerator I J) F}
    (h : ShiftXY i a) : ShiftXY i (directPsiDz g₂ i a) := by
  classical
  induction h with
  | const a =>
    rw [show directPsiDz (J:=J) g₂ i (C a) = 0 from (directPsiDz g₂ i).map_algebraMap a,← map_zero C]
    exact .const _
  | x => simpa [directPsiDz,directPsiAxis,pderiv_X,smul_eq_mul,map_ofNat] using
      (ShiftXY.y (F:=F) (J:=J) (i:=i))
  | y =>
    simpa [directPsiDz,directPsiAxis,pderiv_X,smul_eq_mul,map_ofNat] using
      (ShiftXY.sub (i:=i) (J:=J) (ShiftXY.mul (.const (6:F)) (.mul .x .x)) (.const (g₂/2)))
  | add _ _ ha hb => rw [map_add]; exact .add ha hb
  | sub _ _ ha hb => rw [map_sub]; exact .sub ha hb
  | mul a b ha hb => rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]; exact .add (.mul a hb) (.mul b ha)

theorem chosenShiftFlow (g₂ : F) (i : I)
    (φ : MvPolynomial (ChosenGenerator I J) F →+* MvPowerSeries (Fin d) K)
    (hc : ∀ a j, MvPowerSeries.pderiv j (φ (C a)) = 0) (u w : Fin d → K)
    (flow : ∀ r j, MvPowerSeries.pderiv j (φ (X (directPsiAxis i r))) =
      MvPowerSeries.C (u j) * φ (directPsiDz g₂ i (X (directPsiAxis i r))) +
      if r = 0 then MvPowerSeries.C (w j) else 0)
    (r : Fin 3) (n : ℕ) (j : Fin d) :
    MvPowerSeries.pderiv j (φ (directPsiDeriv g₂ i r n)) =
      MvPowerSeries.C (u j) * φ (directPsiDeriv g₂ i r (n+1)) +
      if n = 0 ∧ r = 0 then MvPowerSeries.C (w j) else 0 := by
  classical
  unfold directPsiDeriv
  rw [Function.iterate_succ_apply']
  cases n with
  | zero => simpa using flow r j
  | succ n =>
    simp only [Nat.succ_ne_zero,false_and,if_false,add_zero]
    have ha : ShiftXY i ((directPsiDz (J:=J) g₂ i)^[n+1] (X (directPsiAxis i r))) := by
      induction n with
      | zero =>
        fin_cases r
        · simpa [directPsiDz,directPsiAxis,pderiv_X,smul_eq_mul,map_ofNat] using
            (ShiftXY.x (F:=F) (J:=J) (i:=i))
        · exact ShiftXY.dz g₂ .x
        · exact ShiftXY.dz g₂ .y
      | succ n ih => rw [Function.iterate_succ_apply']; exact ih.dz g₂
    generalize (directPsiDz g₂ i)^[n+1] (X (directPsiAxis i r)) = a at ha ⊢
    induction ha with
    | const a =>
      rw [hc,show directPsiDz (J:=J) g₂ i (C a) = 0 from (directPsiDz g₂ i).map_algebraMap a,map_zero,mul_zero]
    | x => simpa using flow 1 j
    | y => simpa using flow 2 j
    | add _ _ ha hb => simp only [map_add,ha,hb,mul_add]
    | sub _ _ ha hb => simp only [map_sub,ha,hb,mul_sub]
    | mul _ _ ha hb => simp only [map_mul,Derivation.leibniz,smul_eq_mul,map_add,ha,hb]; ring
#print axioms chosenShiftFlow
end
end Q484.Signed.Direct

