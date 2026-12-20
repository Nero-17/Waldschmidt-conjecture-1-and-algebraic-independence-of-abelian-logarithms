import Q484.SignedFull.DirectFinalJetTorusActualBound
import Q484.SignedFull.DirectFinalJetMass
namespace Q484.Signed.Direct
open Q484.Crystal Q484.JointCrystal Q484.HeightGrid Q484.Smooth MvPolynomial
noncomputable section
variable {I J S F K : Type} [Field F]
def finalJetMarkedChi (s : I → F) (i : I) : MvPolynomial (FinalParam I J S) F :=
  X (.inl (.inl (i,1))) + C (s i)⁻¹

def finalJetMarkedQ (F : Type) [Field F] (i : I) : MvPolynomial (FinalParam I J S) F :=
  X (.inl (.inl (i,0)))

theorem finalJetMarkedChi_degree (s : I → F) (i : I) :
    (finalJetMarkedChi (J:=J) (S:=S) s i).totalDegree = 1 := by
  unfold finalJetMarkedChi
  apply le_antisymm
  · exact (totalDegree_add _ _).trans (by simp)
  · have h := totalDegree_sub (X (.inl (.inl (i,1))) + C (s i)⁻¹ :
      MvPolynomial (FinalParam I J S) F) (C (s i)⁻¹)
    simpa only [add_sub_cancel_right,totalDegree_X,totalDegree_C,max_eq_left (Nat.zero_le _)] using h

theorem finalJetMarkedQ_degree (i : I) :
    (finalJetMarkedQ (J:=J) (S:=S) F i).totalDegree = 1 := totalDegree_X _

section
variable [Field K] (s : I → F) (σ : F →+* K) (m : MarkIndex I J → K)
    (B : S → Matrix (Fin 2) (Fin 2) K)

theorem finalJetMarkedChi_eval (i : I) :
    eval₂Hom σ (manyEntries m B) (finalJetMarkedChi s i) = m (.inl (i,1)) + (σ (s i))⁻¹ := by
  simp [finalJetMarkedChi,manyEntries]

theorem finalJetMarkedQ_eval (i : I) :
    eval₂Hom σ (manyEntries m B) (finalJetMarkedQ F i) = m (.inl (i,0)) := by
  simp [finalJetMarkedQ,manyEntries]

theorem finalJetMarked_true (χ q : I → K)
    (ht : ∀ i, m (.inl (i,1)) = χ i - (σ (s i))⁻¹) (hq : ∀ i, m (.inl (i,0)) = q i) :
    eval₂Hom σ (manyEntries m B) ∘ finalJetMarkedChi s = χ ∧
    eval₂Hom σ (manyEntries m B) ∘ finalJetMarkedQ F = q := by
  constructor <;> funext i
  · simp only [Function.comp_apply,finalJetMarkedChi_eval,ht,sub_add_cancel]
  · exact (finalJetMarkedQ_eval σ m B i).trans (hq i)

theorem finalJetMarked_entry [Fintype (Col I J)] [DecidableEq (Col I J)]
    (curve : I → S) (u : S) (n : ℕ) (row col : J → I) (χ q : I → K)
    (ht : ∀ i, m (.inl (i,1)) = χ i - (σ (s i))⁻¹) (hq : ∀ i, m (.inl (i,0)) = q i)
    (i j : Col I J) :
    eval₂Hom σ (manyEntries m B)
      (finalJetMatrix F curve u n row col (finalJetMarkedChi s) (finalJetMarkedQ F) i j) =
      transportedJet B curve n (fun t k => m (.inl (t,k))) (fun t => m (.inr t))
        row col χ q (Pi.single j 1) u i := by
  obtain ⟨h₁,h₂⟩ := finalJetMarked_true s σ m B χ q ht hq
  rw [finalJetMatrix_map_entry,h₁,h₂]
end

theorem finalJetMarked_norm [NormedField K] [IsUltrametricDist K] (s : I → F)
    (σ : F →+* K) (m : MarkIndex I J → K) (B : S → Matrix (Fin 2) (Fin 2) K)
    {T U Q : ℝ} (ht : ∀ i, ‖m (.inl (i,1))‖ ≤ T) (hs : ∀ i, ‖(σ (s i))⁻¹‖ ≤ U)
    (hq : ∀ i, ‖m (.inl (i,0))‖ ≤ Q) :
    (∀ i, ‖eval₂Hom σ (manyEntries m B) (finalJetMarkedChi s i)‖ ≤ max T U) ∧
    (∀ i, ‖eval₂Hom σ (manyEntries m B) (finalJetMarkedQ F i)‖ ≤ Q) := by
  constructor <;> intro i
  · rw [finalJetMarkedChi_eval]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (ht i) (hs i))
  · rw [finalJetMarkedQ_eval]
    exact hq i

#print axioms finalJetMarked_entry
#print axioms finalJetMarked_norm
#print axioms finalJetMarkedChi_degree
end
end Q484.Signed.Direct
