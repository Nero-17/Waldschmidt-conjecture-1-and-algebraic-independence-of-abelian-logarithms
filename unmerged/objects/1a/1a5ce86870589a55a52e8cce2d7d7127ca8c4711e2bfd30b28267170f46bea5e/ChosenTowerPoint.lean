import Q484.HeightFull.ChosenTowerLetter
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
local instance towerPointLabFinite {I : Type} [LinearOrder I] [Fintype I] :
    ∀ i, Fintype (Labels (upperMarks (I := I)) i) := modeLabelsFintype


theorem chosenTowerPoint (n : ℕ) (g₂ : F) (c t : I → F) (e : Fin d ≃ Col I J)
    (x : ChosenGenerator I J → F) (u : I → Fin 3 → F) (τ : J → Bool → F)
    {S : Type} (q : S → MvPolynomial (Unit × P L₀) F) (s : S) (k : Fin d → ℕ)
    (ok : Prop) (v : Values (F:=F) L₀)
    (h : ok → ∀ j, aeval (rawPsiPoint x c (fun j : J => j.val.1) (fun j => j.val.2) u τ)
        (chosenTowerVar (I:=I) (F:=F) j) = ratio (point ok v) j) :
    (if ok then letterCoeff (rename (psiPReindex L₀) (q s))
      (rawPsiCoord x n g₂ c t (fun j : J => j.val.1) (fun j => j.val.2) e u τ (windowPsiLabels I)) k else 0) =
      Q484.HeightFull.jetAtPoint (denom L₀)
        (fun i => frameW g₂ (fun a l => t (windowUpperLabels I ⟨a,l⟩).val.2)
          (chosenTowerFrame n e i)) q (point ok v) s k := by
  by_cases ho : ok
  · rw [if_pos ho,jetAtPoint_on _ _ _ _ ((valid ok v).mpr ho)]
    have result := chosenTowerLetter n g₂ c t e x u τ q s k
    dsimp only at result
    rw [result,funext (h ho)]
    rfl
  · rw [if_neg ho,Q484.HeightFull.jetAtPoint,if_neg (mt (valid ok v).mp ho)]
#print axioms chosenTowerPoint
end
end Q484.Signed.Direct
