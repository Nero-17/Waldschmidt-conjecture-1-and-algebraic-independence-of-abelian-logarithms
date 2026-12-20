import Q484.JointCrystal.ManyArithmeticScalarSlice
import Q484.SignedFull.DirectFinalJetMatrix
import Q484.SignedFull.DirectRegManyJet
namespace Q484.JointCrystal
open Q484.Signed.Direct Q484.CrystalFull Q484.Crystal Q484.Criterion Q484.Tensor Matrix MvPolynomial
noncomputable section
variable {I J S F E : Type} [Field F] [NormedField E] [CharZero E] [Fintype S] [DecidableEq S]
    {N : ℕ}
abbrev SignedSlot (I J S : Type) := MarkIndex I J ⊕ Option (Letter S)
def signedSlot : FinalParam I J S → SignedSlot I J S :=
  Sum.elim Sum.inl (fun t => .inr (some (some t.1,t.2)))

theorem signedSlot_eval (φ : F →+* E) (marks : MarkIndex I J → E)
    (B : S → Frame E) (a : ManyNode S N) (fp fa : E)
    (hb : ∀ s, (B s).det = 1) (f : MvPolynomial (FinalParam I J S) F) :
    eval₂Hom φ (Sum.elim marks (manyWordPoint B a fp fa)) (rename signedSlot f) =
      eval₂Hom φ (manyEntries marks (fun s => (B s)⁻¹ * manyNodeMatrix E a s)) f := by
  rw [← manyJetPoint_eq B a fp fa hb]
  induction f using MvPolynomial.induction_on with
  | C x => simp
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f i hf =>
    rw [map_mul,map_mul,hf,rename_X,map_mul,eval₂Hom_X,eval₂Hom_X]
    cases i <;> rfl

theorem signedSlot_scalar (φ : F →+* E) (marks : MarkIndex I J → E)
    (B : S → Frame E) (a : ManyNode S N) (fp fa : E)
    (hb : ∀ s, (B s).det = 1) (w : ℕ) :
    eval₂Hom φ (Sum.elim marks (manyWordPoint B a fp fa))
      (manyScalarPolynomial F S (SignedSlot I J S) w Sum.inr) = 1 - fp/fa := by
  rw [← manyJetPoint_eq B a fp fa hb]
  simp [manyScalarPolynomial,manyJetPoint,manySlot,manyEntries]

end
end Q484.JointCrystal
#print axioms Q484.JointCrystal.signedSlot_eval
#print axioms Q484.JointCrystal.signedSlot_scalar
