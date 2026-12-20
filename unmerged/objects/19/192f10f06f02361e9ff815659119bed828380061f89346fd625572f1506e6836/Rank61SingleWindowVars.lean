import Q484.HeightFull.ChosenTowerPoint
namespace Q484.Signed.Direct
open Q484.Height Q484.HeightGrid Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.Crystal MvPolynomial
open scoped Classical
set_option maxHeartbeats 1400000

private theorem rank61SingleVarImage {I J : Type} {L : PsiAxis I → Type} (axis : Sigma L ≃ J) :
    ∀ j, ∃ z, psiChartVar axis z = some j := by
  rintro ((_ | (ir | ⟨j,b⟩)) | j)
  · exact ⟨((),some (.inl ())),rfl⟩
  · exact ⟨((),some (.inr (.inl ir))),rfl⟩
  · cases b
    · refine ⟨((),some (.inr (.inr (axis.symm j,2)))),?_⟩
      simp [psiChartVar]
    · refine ⟨((),some (.inr (.inr (axis.symm j,1)))),?_⟩
      simp [psiChartVar]
  · refine ⟨((),some (.inr (.inr (axis.symm j,0)))),?_⟩
    simp [psiChartVar]

variable {I F : Type} [LinearOrder I] [Field F] [CharZero F]
local notation "L₀" => Labels (upperMarks (I:=I))
local notation "J" => PairIndex I

theorem rank61SingleWindowVars {Y : Type} (ok : Y → Prop)
    (a : Y → Values (F:=F) L₀) (raw : Y → PsiGenerator I J → F)
    (h : ∀ y, ok y → ∀ j, aeval (raw y) (chosenTowerVar (I:=I) (F:=F) j) =
      ratio (point (ok y) (a y)) j) :
    ∀ y, ok y → ∀ j, ∃ k, ratio (point (ok y) (a y)) k = raw y j := by
  intro y hy j
  obtain ⟨z,hz⟩ := rank61SingleVarImage (windowPsiLabels I) j
  refine ⟨(psiPReindex L₀).symm z,?_⟩
  rw [← h y hy, chosenTowerVar, Equiv.apply_symm_apply, hz]
  exact aeval_X (raw y) j

#print axioms rank61SingleWindowVars
end Q484.Signed.Direct
