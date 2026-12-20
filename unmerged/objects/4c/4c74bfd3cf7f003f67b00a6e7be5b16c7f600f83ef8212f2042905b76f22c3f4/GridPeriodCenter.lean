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
    simp [e,p,centerIndex,modeColumns,flipLabel,columnFlip,columnSplit,
      centerExtend,Q484.FourierCut.gridPoint,residuePoint]
    <;> ring

#print axioms gridPeriodCenter
end
end Q484.Height.ComplexFactor
