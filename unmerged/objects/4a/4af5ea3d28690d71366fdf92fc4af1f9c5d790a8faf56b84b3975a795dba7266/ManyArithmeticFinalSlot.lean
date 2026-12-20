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
    simp only [map_mul,hf,rename_X,eval₂Hom_X',eval₂Hom_X]
    cases i <;> rfl

theorem signedSlot_scalar (φ : F →+* E) (marks : MarkIndex I J → E)
    (B : S → Frame E) (a : ManyNode S N) (fp fa : E)
    (hb : ∀ s, (B s).det = 1) (w : ℕ) :
    eval₂Hom φ (Sum.elim marks (manyWordPoint B a fp fa))
      (manyScalarPolynomial F S (SignedSlot I J S) w Sum.inr) = 1 - fp/fa := by
  rw [← manyJetPoint_eq B a fp fa hb]
  simp [manyScalarPolynomial,manyJetPoint,manySlot,manyEntries]

theorem signedSlot_slice (φ : F →+* E) (marks : MarkIndex I J → E)
    (B : S → Frame E) (a : ManyNode S N) (fp fa : E)
    (hb : ∀ s, (B s).det = 1) (w : ℕ)
    {Z W X₀ Y : Type} [Fintype X₀] [DecidableEq X₀]
    (op : Z → Matrix X₀ X₀ (MvPolynomial (FinalParam I J S) F))
    (words : W → List Z) (out : Matrix Y X₀ F) (input : Matrix X₀ Y F) :
    (sliceMatrix (fun z => (op z).map (rename signedSlot)) words
      (manyScalarPolynomial F S (SignedSlot I J S) w Sum.inr • out.map C) (input.map C)).map
      (eval₂Hom φ (Sum.elim marks (manyWordPoint B a fp fa))) =
    sliceMatrix (fun z => (op z).map (eval₂Hom φ
      (manyEntries marks (fun s => (B s)⁻¹ * manyNodeMatrix E a s)))) words
      ((1 - fp/fa) • out.map φ) (input.map φ) := by
  rw [sliceMatrix_map]
  congr 1
  · funext z
    ext i j : 1
    exact signedSlot_eval φ marks B a fp fa hb _
  · ext i j : 1
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, signedSlot_scalar φ marks B a fp fa hb]
    simp
  · ext i j : 1
    simp

theorem signedSlot_grid (w : ℕ)
    {Z W X₀ Y : Type} [Fintype X₀] [DecidableEq X₀]
    (op : Z → Matrix X₀ X₀ (MvPolynomial (FinalParam I J S) F))
    (words : W → List Z) (out : Matrix Y X₀ F) (input : Matrix X₀ Y F)
    (x : SignedSlot I J S → Fin N) :
    (sliceMatrix (fun z => (op z).map (rename signedSlot)) words
      (manyScalarPolynomial F S (SignedSlot I J S) w Sum.inr • out.map C) (input.map C)).map
      (eval fun i => ((x i).val : F)) =
    sliceMatrix (fun z => (op z).map (eval fun i => ((x (signedSlot i)).val : F))) words
      (((manyWordWeight (x ∘ Sum.inr) (fun _ : Fin (2*w) => (none,0,0))) : F) • out) input := by
  rw [many_scalar_slice_grid]
  congr 1
  funext z
  ext i j : 1
  simp only [Matrix.map_apply]
  induction op z i j using MvPolynomial.induction_on with
  | C x => simp
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f i hf => simp only [map_mul,hf,rename_X,eval_X]

end
end Q484.JointCrystal
#print axioms Q484.JointCrystal.signedSlot_grid
#print axioms Q484.JointCrystal.signedSlot_slice
#print axioms Q484.JointCrystal.signedSlot_eval
#print axioms Q484.JointCrystal.signedSlot_scalar




