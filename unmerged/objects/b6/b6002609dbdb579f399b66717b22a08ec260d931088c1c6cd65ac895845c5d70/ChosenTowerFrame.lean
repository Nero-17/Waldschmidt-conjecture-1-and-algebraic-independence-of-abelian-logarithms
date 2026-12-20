import Q484.HeightFull.ChosenWindowPsiLabels
import Q484.HeightComplex.FactorModeGrid
import Q484.SignedFull.DirectPsiRawFlowCoord

namespace Q484.Signed.Direct
open Q484.Height Q484.HeightGrid Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.Crystal MvPolynomial
noncomputable section
open scoped Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true
variable {I F : Type} [LinearOrder I] [Fintype I] [Field F] [CharZero F] {d : ℕ}
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
local notation "L₀" => Labels (upperMarks (I:=I))
local notation "J" => PairIndex I

def chosenTowerFrame (n : ℕ) (e : Fin d ≃ Col I J) (i : Fin d) : Frame L₀ F :=
  let v := chosenPhysicalTangent (n:F) (Pi.single (e i) 1)
  { scalar := v .scalar
    z := fun a => v (chosenAxis (psiAxisEquiv I a) 0)
    t := fun a => v (chosenAxis (psiAxisEquiv I a) 1)
    alpha := fun a j => v (.center (windowUpperLabels I ⟨a,j⟩)) }

def chosenTowerVar (j : Unit × P L₀) : MvPolynomial (PsiGenerator I J) F :=
  (psiChartVar (windowPsiLabels I) (psiPReindex L₀ j)).elim 1 X

theorem chosenTowerFrame_eval (n : ℕ) (g₂ : F) (t : I → F) (e : Fin d ≃ Col I J)
    (i : Fin d) (j : Unit × P L₀) :
    aeval chosenTowerVar
      (frameW g₂ (fun a l => t (windowUpperLabels I ⟨a,l⟩).val.2)
        (chosenTowerFrame n e i) j) =
      hjetField (rawPsiField n g₂ t (fun j => j.val.1) (fun j => j.val.2) e) i
        (chosenTowerVar j) := by
  let V := rawPsiField n g₂ t (fun j : J => j.val.1) (fun j => j.val.2) e
  rcases j with ⟨_, _ | (_ | (⟨a,r⟩ | ⟨⟨a,l⟩,r⟩))⟩
  · change aeval chosenTowerVar (0 : MvPolynomial (Unit × P L₀) F) = hjetField V i 1
    rw [map_zero,Derivation.map_one_eq_zero]
  · change _ = hjetField V i (X (.inl (.inl ())))
    rw [hjetField_X,frameW,aeval_C]
    rfl
  · change _ = hjetField V i (X (.inl (.inr (.inl (psiAxisEquiv I a,r)))))
    rw [hjetField_X]
    have hw : chosenTowerVar (F:=F) (w L₀ a) = X (.inl (.inr (.inl (psiAxisEquiv I a,1)))) := rfl
    have hw' : chosenTowerVar (F:=F) (w' L₀ a) = X (.inl (.inr (.inl (psiAxisEquiv I a,2)))) := rfl
    fin_cases r <;> simp only [Fin.reduceFinMk,Fin.zero_eta] <;>
      simp only [frameW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_fin_one, Function.comp_apply, Matrix.cons_val_succ,
        map_add, map_mul, map_sub, map_pow, aeval_C, aeval_X, hw, hw']
    · rw [add_comm]; rfl
    · rfl
    · rfl
  · cases a with
    | inr a => exact Empty.elim l
    | inl a =>
      let h : J := ⟨(a,l.val),l.property⟩
      have hw' : chosenTowerVar (F:=F) (w' L₀ (.inl a)) = X (.inl (.inr (.inl (.inl a,2)))) := rfl
      have hi : chosenTowerVar (F:=F) (MarkedProjection.inv L₀ (.inl a) l) = X (.inr h) := rfl
      have hy : chosenTowerVar (F:=F) (y L₀ (.inl a) l) = X (.inl (.inr (.inr (h,true)))) := rfl
      have hz : chosenTowerVar (F:=F) (yinv L₀ (.inl a) l) = X (.inl (.inr (.inr (h,false)))) := rfl
      change _ = hjetField V i (X (![.inr h, .inl (.inr (.inr (h,true))), .inl (.inr (.inr (h,false)))] r))
      rw [hjetField_X]
      fin_cases r <;> simp only [Fin.reduceFinMk,Fin.zero_eta] <;>
        simp only [frameW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_fin_one, Function.comp_apply, Matrix.cons_val_succ,
          yFactor, map_add, map_mul, map_sub, map_pow, map_neg, aeval_C, aeval_X,
          hw',hi,hy,hz]
      · rw [neg_mul, neg_mul, mul_comm _ (_^2), ← mul_assoc, ← neg_mul, ← neg_mul]
        rfl
      · rw [mul_right_comm (X _ - C _) (C _) (X _)]
        rfl
      · rw [mul_right_comm (X _ - C _) (C _) (X _), neg_mul, ← mul_neg]
        rfl
#print axioms chosenTowerFrame_eval
end
end Q484.Signed.Direct
