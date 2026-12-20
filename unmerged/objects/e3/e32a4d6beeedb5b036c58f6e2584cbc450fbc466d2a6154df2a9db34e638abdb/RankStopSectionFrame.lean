import Q484.HeightFull.ChosenTowerFrame
import Q484.HeightFull.ChosenPhysicalTransport
namespace Q484.Signed.Direct
open Q484.Height Q484.HeightGrid Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.Crystal MvPolynomial
noncomputable section
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
variable {I F : Type} [LinearOrder I] [Fintype I] [Field F] [CharZero F] {d : ℕ}
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
local notation "L₀" => Labels (upperMarks (I:=I))
local notation "J" => PairIndex I

theorem rankStopSectionFrame (n : ℕ) (ix : Fin d ≃ Col I J)
    (g₂ : F) (Y : ∀ a, L₀ a → F) (i : Fin d) (j : Unit × P L₀) :
    frameW g₂ Y (chosenTowerFrame n ix i) j =
    C (chosenColumnFactor (n:F) (ix i)) *
      frameW g₂ Y (standardFrame (L:=F) ((modeColumns I).trans ix.symm) i) j := by
  let e := (modeColumns I).trans ix.symm
  let c := chosenColumnFactor (n:F) (ix i)
  have base (a : modeIndex I) :
      chosenPhysicalTangent (n:F) (Pi.single (ix i) 1) (modeColumns I a) =
      c * (Pi.single i 1 : Fin d → F) (e a) := by
    rw [chosenPhysicalSingle]
    simp [c,e,Pi.single_apply,ix.symm_apply_eq]
  have ax (a : I ⊕ (Bool × Fin 2)) (t : Fin 2) :
      (chosenAxis (psiAxisEquiv I a) t : Col I J) = modeColumns I (some (.inl (a,t))) := by
    rcases a with a | ⟨b,l⟩
    · rfl
    · cases b <;> rfl
  have cent (a : I ⊕ (Bool × Fin 2)) (l : L₀ a) :
      (Col.center (windowUpperLabels I ⟨a,l⟩) : Col I J) = modeColumns I (some (.inr ⟨a,l⟩)) := by
    cases a with
    | inl => rfl
    | inr => exact Empty.elim l
  have hs : (chosenTowerFrame (F:=F) n ix i).scalar = c * (standardFrame (L:=F) e i).scalar := base none
  have hz (a) : (chosenTowerFrame (F:=F) n ix i).z a = c * (standardFrame (L:=F) e i).z a := by
    unfold chosenTowerFrame
    simp only [ax]
    exact base (some (.inl (a,0)))
  have ht (a) : (chosenTowerFrame (F:=F) n ix i).t a = c * (standardFrame (L:=F) e i).t a := by
    unfold chosenTowerFrame
    simp only [ax]
    exact base (some (.inl (a,1)))
  have ha (a l) : (chosenTowerFrame (F:=F) n ix i).alpha a l = c * (standardFrame (L:=F) e i).alpha a l := by
    unfold chosenTowerFrame
    simp only [cent]
    exact base (some (.inr ⟨a,l⟩))
  change _ = C c * frameW g₂ Y (standardFrame (L:=F) e i) j
  rcases j with ⟨_, _ | (_ | (⟨a,r⟩ | ⟨⟨a,l⟩,r⟩))⟩
  · simp [frameW]
  · simp [frameW,hs]
  · fin_cases r <;> simp [frameW,hz,ht] <;> ring
  · fin_cases r <;> simp [frameW,yFactor,hz,ha] <;> ring
#print axioms rankStopSectionFrame
end
end Q484.Signed.Direct
