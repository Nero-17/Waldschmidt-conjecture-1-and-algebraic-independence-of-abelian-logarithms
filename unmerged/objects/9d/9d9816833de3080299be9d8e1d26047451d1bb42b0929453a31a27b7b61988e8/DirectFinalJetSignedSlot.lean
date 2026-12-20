import Q484.JointCrystal.ManyArithmeticFinalSlot
import Q484.SignedFull.DirectFinalJetShiftDegree

namespace Q484.Signed.Direct
open Q484.JointCrystal Q484.HeightGrid Q484.Crystal Q484.CrystalFull Q484.Criterion Q484.Tensor Q484.Readout NumberField MvPolynomial
noncomputable section
variable {I J S F E : Type} [Field F] [Field E] {L : ℕ}

theorem finalJetSigned_degree (P : MvPolynomial (FinalParam I J S) F) :
    (rename signedSlot (finalJetTranslate L P)).totalDegree ≤ P.totalDegree :=
  (totalDegree_rename_le _ _).trans (finalJetTranslate_degree P)

theorem finalJetSigned_integral [NumberField F] {D : Ideal (𝓞 F)}
    {P : MvPolynomial (FinalParam I J S) F} (hp : gridIdealClear D P) :
    gridIdealClear D (rename signedSlot (finalJetTranslate L P)) := by
  have he (Q : MvPolynomial (FinalParam I J S) F) :
      rename signedSlot Q = aeval (fun i => X (signedSlot i) : FinalParam I J S → MvPolynomial (SignedSlot I J S) F) Q := by
    induction Q using MvPolynomial.induction_on with
    | C x => simp
    | add f g hf hg => simp only [map_add,hf,hg]
    | mul_X f i hf => simp only [map_mul,hf,rename_X,aeval_X]
  rw [he]
  refine integral_substitution (fun i : FinalParam I J S =>
    (X (signedSlot i) : MvPolynomial (SignedSlot I J S) F)) ?_ (finalJetTranslate_integral (L:=L) hp)
  intro i m a _
  refine ⟨a * (X (signedSlot i) : MvPolynomial (SignedSlot I J S) (𝓞 F)).coeff m, ?_⟩
  rw [map_mul, ← coeff_map, map_X]

theorem finalJetSigned_eval (φ : F →+* E) (y : SignedSlot I J S → E)
    (P : MvPolynomial (FinalParam I J S) F) :
    eval₂Hom φ y (rename signedSlot P) = eval₂Hom φ (y ∘ signedSlot) P := by
  induction P using MvPolynomial.induction_on with
  | C x => simp
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f i hf => simp only [map_mul,hf,rename_X,eval₂Hom_X',eval₂Hom_X,Function.comp_apply]

def finalJetSignedPreimage (L : ℕ) (m : MarkIndex I J → E)
    (B : S → Matrix (Fin 2) (Fin 2) E) : SignedSlot I J S → E
  | .inl i => finalJetPreimage L m B (.inl i)
  | .inr (some (some s,ij)) => finalJetPreimage L m B (.inr (s,ij))
  | _ => 0

theorem finalJetSigned_target (φ : F →+* E) (m : MarkIndex I J → E)
    (B : S → Matrix (Fin 2) (Fin 2) E) (P : MvPolynomial (FinalParam I J S) F) :
    eval₂Hom φ (finalJetSignedPreimage L m B) (rename signedSlot (finalJetTranslate L P)) =
      eval₂Hom φ (manyEntries m B) P := by
  rw [finalJetSigned_eval]
  have h : finalJetSignedPreimage L m B ∘ signedSlot = finalJetPreimage L m B := by
    funext i
    cases i <;> rfl
  rw [h,finalJetTranslate_target]

#print axioms finalJetSigned_degree
#print axioms finalJetSigned_integral
#print axioms finalJetSigned_target
end
end Q484.Signed.Direct
