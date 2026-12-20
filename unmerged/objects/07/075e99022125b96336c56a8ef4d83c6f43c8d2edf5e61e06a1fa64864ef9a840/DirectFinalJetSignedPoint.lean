import Q484.SignedFull.DirectFinalJetSignedSlot

namespace Q484.Signed.Direct
open Q484.JointCrystal Q484.Crystal Q484.CrystalFull Q484.Criterion Q484.Tensor Q484.Readout MvPolynomial
noncomputable section
variable {I J S F E : Type} [Field F] [NormedField E] [CharZero E] [Fintype S] [DecidableEq S]
    {N L : ℕ}

def finalJetWordPoint (L : ℕ) (B : S → Frame E) (a : ManyNode S N) (fp fa : E) :
    Option (Letter S) → E
  | some (some s,i,j) => manyWordPoint B a fp fa (some (some s,i,j)) -
      ((if i = j then 2*L else 0 : ℕ) : E)
  | k => manyWordPoint B a fp fa k

def finalJetSignedPoint (L : ℕ) (m : MarkIndex I J → E) (B : S → Frame E)
    (a : ManyNode S N) (fp fa : E) : SignedSlot I J S → E :=
  Sum.elim m (finalJetWordPoint L B a fp fa)

theorem finalJetSigned_unused (φ : F →+* E) (m : MarkIndex I J → E)
    (B : S → Frame E) (y : Option (Letter S) → E)
    (hy : ∀ s i j, y (some (some s,i,j)) = B s i j - ((if i = j then 2*L else 0 : ℕ) : E))
    (P : MvPolynomial (FinalParam I J S) F) :
    eval₂Hom φ (Sum.elim m y) (rename signedSlot (finalJetTranslate L P)) =
      eval₂Hom φ (manyEntries m B) P := by
  rw [finalJetSigned_eval]
  have h : Sum.elim m y ∘ signedSlot = finalJetPreimage L m B := by
    funext i
    rcases i with i | ⟨s,i,j⟩
    · simp [signedSlot,finalJetPreimage,finalJetOffset,manyEntries]
    · exact hy s i j
  rw [h,finalJetTranslate_target]

theorem finalJetSigned_point_eval (φ : F →+* E) (m : MarkIndex I J → E)
    (B : S → Frame E) (a : ManyNode S N) (fp fa : E) (hb : ∀ s, (B s).det = 1)
    (P : MvPolynomial (FinalParam I J S) F) :
    eval₂Hom φ (finalJetSignedPoint L m B a fp fa) (rename signedSlot (finalJetTranslate L P)) =
      eval₂Hom φ (manyEntries m (fun s => (B s)⁻¹ * manyNodeMatrix E a s)) P := by
  apply finalJetSigned_unused φ m _ (finalJetWordPoint L B a fp fa)
  intro s i j
  rw [finalJetWordPoint, ← manyJetPoint_eq B a fp fa hb]
  rfl

theorem finalJetSigned_node_eval (φ : F →+* E) (m : MarkIndex I J → E)
    (a : ManyNode S N) (fp fa : E) (P : MvPolynomial (FinalParam I J S) F) :
    eval₂Hom φ (finalJetSignedPoint L m (fun _ => 1) a fp fa) (rename signedSlot (finalJetTranslate L P)) =
      eval₂Hom φ (manyEntries m (manyNodeMatrix E a)) P := by
  simpa using finalJetSigned_point_eval (L:=L) φ m (fun _ => 1) a fp fa (fun _ => by simp) P

#print axioms finalJetSigned_unused
#print axioms finalJetSigned_point_eval
#print axioms finalJetSigned_node_eval
end
end Q484.Signed.Direct
