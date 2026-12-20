import Q484.JointCrystal.ManyArithmeticShiftSlice
import Q484.HeightFull.ChosenSignedSingle
namespace Q484.JointCrystal
open Q484.Signed.Direct Q484.CrystalFull Q484.Crystal Q484.Criterion Q484.Tensor Q484.Readout Matrix MvPolynomial
noncomputable section
variable {I J S F E : Type} [Field F] [NormedField E] [CharZero E] [Fintype S] [DecidableEq S]
    {N : ℕ}
set_option maxHeartbeats 1200000
theorem chosenSignedEntries {K Z W X₀ Y : Type} [Field K] [Fintype X₀] [DecidableEq X₀]
    (k L : ℕ) (σ : F →+* K) (τ : K →+* E) (marks : MarkIndex I J → E)
    (B : S → Frame E) (a : ManyNode S N) (fp fa : E) (hb : ∀ s, (B s).det = 1)
    (x : SignedSlot I J S → K) (hx : τ ∘ x = finalJetSignedPoint L marks B a fp fa)
    (op : Z → Matrix X₀ X₀ (MvPolynomial (SignedSlot I J S) F))
    (words : W → List Z) (out : Matrix Y X₀ F) (input : Matrix X₀ Y F)
    (endpoint : Matrix (W × Y) Y F) (ε : ℝ) :
    let D := sliceMatrix op words (out.map C) (input.map C)
    let T := sliceMatrix op words
      (manyScalarPolynomial F S (SignedSlot I J S) k Sum.inr • out.map C) (input.map C)
    (∀ i j, ‖τ (σ (endpoint i j)) - τ (eval x (MvPolynomial.map σ (D i j)))‖ ≤ ε) →
    ∀ i j, ∃ a₁ b₁ : (Fin (2*k) → Letter S) → E,
      τ (σ (endpoint i j)) = ∑ w, a₁ w * pureCoordinates (2*k) (manyDirection S E) w ∧
      τ (eval x (MvPolynomial.map σ (T i j))) = ∑ w, b₁ w * manyReceivingJet k B a fp fa w ∧
      ∀ w, ‖a₁ w - b₁ w‖ ≤ ε := by
  intro D T h i j
  have hpoint (z) : τ (x z) = finalJetSignedPoint L marks B a fp fa z := congrFun hx z
  have hs : τ (eval x (MvPolynomial.map σ
      (manyScalarPolynomial F S (SignedSlot I J S) k Sum.inr))) = 1 - fp/fa := by
    simpa only [manyScalarPolynomial,map_sub,map_one,map_mul,map_pow,map_X,eval_X,hpoint,eval₂Hom_X']
      using signedShift_scalar L (τ.comp σ) marks B a fp fa hb k
  refine chosenSignedSingle k B a fp fa _ _ _ hb ?_ (h i j)
  have heq : T i j = manyScalarPolynomial F S (SignedSlot I J S) k Sum.inr * D i j := by
    simp only [T,D,sliceMatrix,Matrix.of_apply,Matrix.mul_apply,Matrix.smul_apply,
      smul_eq_mul,Finset.mul_sum,mul_assoc]
  rw [heq,map_mul,map_mul,map_mul,hs]
#print axioms chosenSignedEntries
end
end Q484.JointCrystal
