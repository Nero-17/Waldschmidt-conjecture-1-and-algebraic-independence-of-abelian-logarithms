import Q484.SignedFull.DirectFinalJetSignedPoint
namespace Q484.JointCrystal
open Q484.Signed.Direct Q484.CrystalFull Q484.Crystal Q484.Criterion Q484.Tensor Matrix MvPolynomial
noncomputable section
variable {I J S F E : Type} [Field F] [NormedField E] [CharZero E] [Fintype S] [DecidableEq S]
    {N : ℕ}
theorem signedShift_scalar (L : ℕ) (φ : F →+* E) (marks : MarkIndex I J → E)
    (B : S → Frame E) (a : ManyNode S N) (fp fa : E)
    (hb : ∀ s, (B s).det = 1) (w : ℕ) :
    eval₂Hom φ (finalJetSignedPoint L marks B a fp fa)
      (manyScalarPolynomial F S (SignedSlot I J S) w Sum.inr) = 1 - fp/fa := by
  simpa only [manyScalarPolynomial,map_sub,map_one,map_mul,map_pow,eval₂Hom_X',
    finalJetSignedPoint,Sum.elim_inr,finalJetWordPoint] using signedSlot_scalar φ marks B a fp fa hb w
theorem signedShift_slice (L : ℕ) (φ : F →+* E) (marks : MarkIndex I J → E)
    (B : S → Frame E) (a : ManyNode S N) (fp fa : E)
    (hb : ∀ s, (B s).det = 1) (w : ℕ)
    {Z W X₀ Y : Type} [Fintype X₀] [DecidableEq X₀]
    (op : Z → Matrix X₀ X₀ (MvPolynomial (FinalParam I J S) F))
    (words : W → List Z) (out : Matrix Y X₀ F) (input : Matrix X₀ Y F) :
    (sliceMatrix (fun z => (op z).map (fun f => rename signedSlot (finalJetTranslate L f))) words
      (manyScalarPolynomial F S (SignedSlot I J S) w Sum.inr • out.map C) (input.map C)).map
      (eval₂Hom φ (finalJetSignedPoint L marks B a fp fa)) =
    sliceMatrix (fun z => (op z).map (eval₂Hom φ
      (manyEntries marks (fun s => (B s)⁻¹ * manyNodeMatrix E a s)))) words
      ((1 - fp/fa) • out.map φ) (input.map φ) := by
  rw [sliceMatrix_map]
  congr 1
  · funext z
    ext i j : 1
    exact finalJetSigned_point_eval (L:=L) φ marks B a fp fa hb _
  · ext i j : 1
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, signedShift_scalar L φ marks B a fp fa hb]
    simp
  · ext i j : 1
    simp


end
end Q484.JointCrystal
#print axioms Q484.JointCrystal.signedShift_slice
