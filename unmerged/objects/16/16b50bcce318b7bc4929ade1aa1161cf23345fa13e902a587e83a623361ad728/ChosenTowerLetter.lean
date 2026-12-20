import Q484.HeightFull.ChosenTowerFrame
import Q484.SignedFull.DirectPsiRawDataReindex
import Q484.PositiveSection.ZeroWordEval
import Q484.HeightFull.JetAtPoint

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
local instance towerLetterLabFinite {I : Type} [LinearOrder I] [Fintype I] :
    ∀ i, Fintype (Labels (upperMarks (I := I)) i) := modeLabelsFintype

theorem chosenTowerLetter (n : ℕ) (g₂ : F) (c t : I → F) (e : Fin d ≃ Col I J)
    (x : ChosenGenerator I J → F) (u : I → Fin 3 → F) (τ : J → Bool → F)
    {S : Type} (q : S → MvPolynomial (Unit × P L₀) F) (s : S) (k : Fin d → ℕ) :
    let row := fun j : J => j.val.1
    let col := fun j : J => j.val.2
    let W := fun i => frameW g₂ (fun a l => t (windowUpperLabels I ⟨a,l⟩).val.2)
      (chosenTowerFrame n e i)
    let pt := rawPsiPoint x c row col u τ
    letterCoeff (rename (psiPReindex L₀) (q s))
      (rawPsiCoord x n g₂ c t row col e u τ (windowPsiLabels I)) k =
      aeval (fun j => aeval pt (chosenTowerVar (F:=F) (I:=I) j)) (mixedJetPoly W q s k) := by
  intro row col W pt
  let D := hjetField (rawPsiField n g₂ t row col e)
  let ev : MvPolynomial (PsiGenerator I J) F →ₐ[F] F := aeval pt
  let X₀ := chosenTowerVar (I:=I) (F:=F)
  have he : ⇑ev = ⇑(eval pt) := by
    have hh : ev.toRingHom = eval pt := by ext <;> simp [ev]
    exact funext fun z => DFunLike.congr_fun hh z
  have coord : rawPsiCoord x n g₂ c t row col e u τ (windowPsiLabels I) ∘ psiPReindex L₀ =
      (fun j => algebraicJet (fun i => D i) ev (X₀ j)) := by
    funext j
    rw [Function.comp_apply,rawPsiCoord_flow,he]
    rfl
  rw [psiRawLetterRename,coord,← zeroWordJet D ev X₀]
  exact mixedJetPoly_eval W q X₀ D (chosenTowerFrame_eval n g₂ t e) ev (AlgHom.id F F) s k
#print axioms chosenTowerLetter
end
end Q484.Signed.Direct
