import Q484.HeightComplex.FactorModeTwist
import Q484.HeightComplex.FactorModeGrid
import Q484.Height.ColumnProduct
import Q484.MixedFull.SignedSample

namespace Q484.Height.ComplexFactor
open Q484.Crystal MarkedProjection Q484.Mixed Q484.FourierCut
open scoped Matrix
noncomputable section
set_option maxHeartbeats 1800000
variable {d N : ℕ} [NeZero N] {I : Type} [LinearOrder I]
  (f : Col I (PairIndex I) ≃ Fin d)
  (Ω : Matrix (Fin 2) (Fin 2) ℂ)
  (b : I → Fin 2 → ℂ) (γ : PairIndex I → ℂ)
  (y : Fin d → ZMod N)

theorem gridPeriodCenter (i : I ⊕ (Bool × Fin 2)) (j : Labels (upperMarks (I := I)) i) :
    (periodForms ((modeColumns I).trans f) (fullPeriods f Ω b γ) (columnFlip ∘ f.symm)).γ i j
      (fun l => (Q484.FourierCut.gridPoint (residuePoint y) l : ℂ)) =
    ((columnSplit I N (y ∘ f)).1.1.val : ℂ) * (centerExtend γ i j / N) +
      centerExtend (fun a => modeTau * (-(↑(y (f (.center a))).val : ℂ)) / N) i j := by
  let e := (modeColumns I).trans f
  let p := fun l => (Q484.FourierCut.gridPoint (residuePoint y) l : ℂ)
  change (analyticMatrix e Ω (pureExtend b) (centerExtend γ) *ᵥ
    flipLabel (columnFlip ∘ f.symm) p) (centerIndex e i j) = _
  rw [analytic_center]
  cases i with
  | inr _ => exact Empty.elim j
  | inl i =>
    let a : PairIndex I := ⟨(i,j.val),j.property⟩
    have hp (l : Fin d) : p l = ((y l).val : ℂ) / N := by
      change (↑(((y l).val : ℝ) / N) : ℂ) = _
      rw [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast]
    change γ a * flipLabel (columnFlip ∘ f.symm) p (f .scalar) +
      modeTau * flipLabel (columnFlip ∘ f.symm) p (f (.center a)) =
      ((y (f .scalar)).val : ℂ) * (γ a / N) +
        modeTau * (-(↑(y (f (.center a))).val : ℂ)) / N
    simp only [flipLabel,Function.comp_apply,Equiv.symm_apply_apply,columnFlip,
      Bool.false_eq_true,if_false,if_true,hp]
    ring

theorem gridPeriodCenterExp (a : PairIndex I) :
    Complex.exp (modeTau * (-(↑(y (f (.center a))).val : ℂ)) / N) =
      ZMod.stdAddChar ((columnSplit I N (y ∘ f)).1.2.2 a) := by
  let z := y (f (.center a))
  change Complex.exp (modeTau * (-(↑z.val : ℂ)) / N) = ZMod.stdAddChar (-z)
  have he : Complex.exp (modeTau * z.val / N) = ZMod.stdAddChar z := by
    rw [ZMod.stdAddChar_apply,ZMod.toCircle_apply]
    <;> rfl
  rw [show -z = (-1 : ℤ) • z by simp,AddChar.map_zsmul_eq_zpow,
    ← he,← Complex.exp_int_mul,Int.cast_neg,Int.cast_one]
  congr 1
  ring

#print axioms gridPeriodCenterExp
#print axioms gridPeriodCenter
end
end Q484.Height.ComplexFactor

