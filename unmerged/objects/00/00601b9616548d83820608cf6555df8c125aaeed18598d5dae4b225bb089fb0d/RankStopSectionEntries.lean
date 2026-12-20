import Q484.HeightFull.RankStopSectionFrame
import Q484.HeightFull.RankStopSectionJetScale
import Q484.HeightFull.ChosenTowerPoint
namespace Q484.Signed.Direct
open Q484.Height Q484.HeightGrid Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.Crystal MvPolynomial
open Q484.Mixed Q484.Readout Q484.Local Q484.PositiveSection Q484.HeightFull
noncomputable section
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
variable {I F K : Type} [LinearOrder I] [Fintype I] [Field F] [CharZero F] [Field K] [Algebra K F] {d : ℕ}
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
local notation "L₀" => Labels (upperMarks (I:=I))
local notation "J" => PairIndex I
local instance sectionEntriesLabFinite {I : Type} [LinearOrder I] [Fintype I] :
    ∀ i, Fintype (Labels (upperMarks (I := I)) i) := modeLabelsFintype

theorem rankStopSectionEntries (n : ℕ) (ix : Fin d ≃ Col I J)
    (g₂ : K) (Y : ∀ a, L₀ a → K) {S : Type} (q : S → MvPolynomial (Unit × P L₀) K)
    (pt : Unit → P L₀ → F) (s : S) (k : Fin d → ℕ) :
    jetAtPoint (denom L₀)
      (fun i => frameW (algebraMap K F g₂) (fun a l => algebraMap K F (Y a l)) (chosenTowerFrame n ix i))
      (fun u => MvPolynomial.map (algebraMap K F) (q u)) pt s k =
      (∏ i, chosenColumnFactor (n:F) (ix i) ^ k i) *
        jetAtPoint (denom L₀)
          (fun i => frameW g₂ Y (standardFrame (L:=K) ((modeColumns I).trans ix.symm) i))
          q pt s k := by
  let e := (modeColumns I).trans ix.symm
  let W := fun i => frameW g₂ Y (standardFrame (L:=K) e i)
  let W' := fun i => frameW (algebraMap K F g₂) (fun a l => algebraMap K F (Y a l)) (chosenTowerFrame n ix i)
  have map_ite (P : Prop) [Decidable P] : algebraMap K F (if P then 1 else 0) = if P then 1 else 0 := by split <;> simp
  have h2 : algebraMap K F (2:K) = 2 := by exact map_ofNat _ _
  have h6 : algebraMap K F (6:K) = 6 := by exact map_ofNat _ _
  have hW (i : Fin d) (j : Unit × P L₀) :
      W' i j = C (chosenColumnFactor (n:F) (ix i)) * MvPolynomial.map (algebraMap K F) (W i j) := by
    unfold W' W
    rw [rankStopSectionFrame]
    congr 1
    rcases j with ⟨_, _ | (_ | (⟨a,r⟩ | ⟨⟨a,l⟩,r⟩))⟩
    · simp [frameW]
    · simp [frameW,standardFrame,e,Pi.single_apply,map_ite]
    · fin_cases r <;> simp [frameW,standardFrame,e,Pi.single_apply,map_ite] <;> split_ifs <;> simp [h2,h6]
    · fin_cases r <;> simp [frameW,yFactor,standardFrame,e,Pi.single_apply,map_ite] <;> split_ifs <;> simp [h2,h6]
  unfold jetAtPoint
  split
  · rw [orbitBaseJet_mixed (L:=K),rankStopSectionJetScale _ W' _ hW]
    unfold orbitBaseJet
    simp only [map_mul,eval₂Hom_C]
    rfl
  · rw [mul_zero]

theorem rankStopSectionRaw (n : ℕ) (ix : Fin d ≃ Col I J)
    (g₂ : K) (c t : I → F) (Y : ∀ a, L₀ a → K)
    (hY : ∀ a l, t (windowUpperLabels I ⟨a,l⟩).val.2 = algebraMap K F (Y a l))
    (x : ChosenGenerator I J → F) (u : I → Fin 3 → F) (τ : J → Bool → F)
    {S : Type} (q : S → MvPolynomial (Unit × P L₀) K) (s : S) (k : Fin d → ℕ)
    (ok : Prop) (v : Values (F:=F) L₀)
    (h : ok → ∀ j, aeval (rawPsiPoint x c (fun j : J => j.val.1) (fun j => j.val.2) u τ)
        (chosenTowerVar (I:=I) (F:=F) j) = ratio (point ok v) j) :
    (if ok then letterCoeff (rename (psiPReindex L₀) (MvPolynomial.map (algebraMap K F) (q s)))
      (rawPsiCoord x n (algebraMap K F g₂) c t (fun j : J => j.val.1) (fun j => j.val.2)
        ix u τ (windowPsiLabels I)) k else 0) =
      (∏ i, chosenColumnFactor (n:F) (ix i) ^ k i) *
        jetAtPoint (denom L₀)
          (fun i => frameW g₂ Y (standardFrame (L:=K) ((modeColumns I).trans ix.symm) i))
          q (point ok v) s k := by
  refine (chosenTowerPoint n (algebraMap K F g₂) c t ix x u τ
    (fun a => MvPolynomial.map (algebraMap K F) (q a)) s k ok v h).trans ?_
  simp only [hY]
  exact rankStopSectionEntries n ix g₂ Y q (point ok v) s k

#print axioms rankStopSectionRaw
#print axioms rankStopSectionEntries
end
end Q484.Signed.Direct
