import Q484.HeightFull.ChosenTowerLetter
import Q484.SignedFull.DirectPsiRawManyFlowActual
import Q484.HeightComplex.FrameManyDerivation
namespace Q484.Signed.Direct
open Q484.Height Q484.HeightGrid Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.Crystal MvPolynomial
open Q484.Mixed Q484.Readout Q484.Local Q484.PositiveSection Q484.HeightFull
noncomputable section
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true
variable {I F : Type} [LinearOrder I] [Fintype I] [Field F] [CharZero F] {d : ℕ}
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
local notation "L₀" => Labels (upperMarks (I:=I))
local notation "J" => PairIndex I
local instance towerManyLetterLabFinite {I : Type} [LinearOrder I] [Fintype I] :
    ∀ i, Fintype (Labels (upperMarks (I := I)) i) := modeLabelsFintype

theorem chosenTowerManyFrame_eval (n : ℕ) (g₂ : PsiAxis I → F) (t : I → F) (e : Fin d ≃ Col I J)
    (i : Fin d) (j : Unit × P L₀) :
    aeval chosenTowerVar
      (frameManyW (g₂ ∘ psiAxisEquiv I) (fun a l => t (windowUpperLabels I ⟨a,l⟩).val.2)
        (chosenTowerFrame n e i) j) =
      hjetField (rawPsiManyField n g₂ t (fun j => j.val.1) (fun j => j.val.2) e) i
        (chosenTowerVar j) := by
  let V := rawPsiManyField n g₂ t (fun j : J => j.val.1) (fun j => j.val.2) e
  rcases j with ⟨_, _ | (_ | (⟨a,r⟩ | ⟨⟨a,l⟩,r⟩))⟩
  · change aeval chosenTowerVar (0 : MvPolynomial (Unit × P L₀) F) = hjetField V i 1
    rw [map_zero,Derivation.map_one_eq_zero]
  · change _ = hjetField V i (X (.inl (.inl ())))
    rw [hjetField_X,frameManyW,aeval_C]
    rfl
  · change _ = hjetField V i (X (.inl (.inr (.inl (psiAxisEquiv I a,r)))))
    rw [hjetField_X]
    have hw : chosenTowerVar (F:=F) (w L₀ a) = X (.inl (.inr (.inl (psiAxisEquiv I a,1)))) := rfl
    have hw' : chosenTowerVar (F:=F) (w' L₀ a) = X (.inl (.inr (.inl (psiAxisEquiv I a,2)))) := rfl
    fin_cases r <;> simp only [Fin.reduceFinMk,Fin.zero_eta] <;>
      simp only [frameManyW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_fin_one, Function.comp_apply, Matrix.cons_val_succ,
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
        simp only [frameManyW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_fin_one, Function.comp_apply, Matrix.cons_val_succ,
          yFactor, map_add, map_mul, map_sub, map_pow, map_neg, aeval_C, aeval_X,
          hw',hi,hy,hz]
      · rw [neg_mul, neg_mul, mul_comm _ (_^2), ← mul_assoc, ← neg_mul, ← neg_mul]
        rfl
      · rw [mul_right_comm (_ - _) _ (X _)]
        rfl
      · rw [mul_right_comm (_ - _) _ (X _), neg_mul, ← mul_neg]
        rfl
theorem chosenTowerManyLetter (n : ℕ) (g₂ : PsiAxis I → F) (c t : I → F) (e : Fin d ≃ Col I J)
    (x : ChosenGenerator I J → F) (u : I → Fin 3 → F) (τ : J → Bool → F)
    {S : Type} (q : S → MvPolynomial (Unit × P L₀) F) (s : S) (k : Fin d → ℕ) :
    let row := fun j : J => j.val.1
    let col := fun j : J => j.val.2
    let W := fun i => frameManyW (g₂ ∘ psiAxisEquiv I) (fun a l => t (windowUpperLabels I ⟨a,l⟩).val.2)
      (chosenTowerFrame n e i)
    let pt := rawPsiPoint x c row col u τ
    letterCoeff (rename (psiPReindex L₀) (q s))
      (rawPsiManyCoord x n g₂ c t row col e u τ (windowPsiLabels I)) k =
      aeval (fun j => aeval pt (chosenTowerVar (F:=F) (I:=I) j)) (mixedJetPoly W q s k) := by
  intro row col W pt
  let D := hjetField (rawPsiManyField n g₂ t row col e)
  let ev : MvPolynomial (PsiGenerator I J) F →ₐ[F] F := aeval pt
  let X₀ := chosenTowerVar (I:=I) (F:=F)
  have he : ⇑ev = ⇑(eval pt) := by
    have hh : ev.toRingHom = eval pt := by ext <;> simp [ev]
    exact funext fun z => DFunLike.congr_fun hh z
  have coord : rawPsiManyCoord x n g₂ c t row col e u τ (windowPsiLabels I) ∘ psiPReindex L₀ =
      (fun j => algebraicJet (fun i => D i) ev (X₀ j)) := by
    funext j k
    rw [Function.comp_apply,he]
    unfold rawPsiManyCoord psiChartPoly
    rw [aeval_X]
    have hh : (fun i => ⇑(D i)) = (fun i p => ∑ b, rawPsiManyField n g₂ t row col e i b * pderiv b p) := by
      funext i p
      exact hjetField_apply _ i p
    rw [hh]
    rfl
  rw [psiRawLetterRename,coord,← zeroWordJet D ev X₀]
  exact mixedJetPoly_eval W q X₀ D (chosenTowerManyFrame_eval n g₂ t e) ev (AlgHom.id F F) s k
#print axioms chosenTowerManyLetter
theorem chosenTowerManyPoint (n : ℕ) (g₂ : PsiAxis I → F) (c t : I → F) (e : Fin d ≃ Col I J)
    (x : ChosenGenerator I J → F) (u : I → Fin 3 → F) (τ : J → Bool → F)
    {S : Type} (q : S → MvPolynomial (Unit × P L₀) F) (s : S) (k : Fin d → ℕ)
    (ok : Prop) (v : Values (F:=F) L₀)
    (h : ok → ∀ j, aeval (rawPsiPoint x c (fun j : J => j.val.1) (fun j => j.val.2) u τ)
        (chosenTowerVar (I:=I) (F:=F) j) = ratio (point ok v) j) :
    (if ok then letterCoeff (rename (psiPReindex L₀) (q s))
      (rawPsiManyCoord x n g₂ c t (fun j : J => j.val.1) (fun j => j.val.2) e u τ (windowPsiLabels I)) k else 0) =
      Q484.HeightFull.jetAtPoint (denom L₀)
        (fun i => frameManyW (g₂ ∘ psiAxisEquiv I) (fun a l => t (windowUpperLabels I ⟨a,l⟩).val.2)
          (chosenTowerFrame n e i)) q (point ok v) s k := by
  by_cases ho : ok
  · rw [if_pos ho,jetAtPoint_on _ _ _ _ ((valid ok v).mpr ho)]
    have result := chosenTowerManyLetter n g₂ c t e x u τ q s k
    dsimp only at result
    rw [result,funext (h ho)]
    rfl
  · rw [if_neg ho,Q484.HeightFull.jetAtPoint,if_neg (mt (valid ok v).mp ho)]
#print axioms chosenTowerManyPoint
end
end Q484.Signed.Direct
