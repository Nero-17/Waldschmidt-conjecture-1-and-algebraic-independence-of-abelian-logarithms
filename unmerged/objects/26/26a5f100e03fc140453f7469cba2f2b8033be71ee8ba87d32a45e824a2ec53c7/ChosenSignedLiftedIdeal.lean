import Q484.HeightFull.ChosenSignedSliceIdeal
import Q484.HeightFull.ChosenSignedCorrectedIdeal
namespace Q484.JointCrystal
open Q484.Signed.Direct Q484.CrystalFull Q484.Crystal Q484.Criterion Q484.Tensor
open Q484.HeightGrid Q484.Smooth NumberField MvPolynomial
variable {I J S F : Type} [Field F] [NumberField F]
theorem signed_lifted_ideal (w : ℕ)
    {Z W X₀ Y : Type} [Fintype X₀] [DecidableEq X₀]
    (pol : Z → Matrix X₀ X₀ (MvPolynomial (FinalParam I J S) F))
    (right : Matrix X₀ X₀ F) (lift : Z → Matrix X₀ X₀ F)
    (words : W → List Z) (out : Matrix Y X₀ F) (input : Matrix X₀ Y F)
    {D E L dout din : Ideal (𝓞 F)} {n : ℕ}
    (hD : D ≠ ⊥) (hE : E ≠ ⊥) (hL : L ≠ ⊥) (hdo : dout ≠ ⊥) (hdi : din ≠ ⊥)
    (hop : ∀ z i j, gridIdealClear D (rename signedSlot (pol z i j)))
    (hr : ∀ i j, IdealClears E (right i j))
    (hlift : ∀ z i j, IdealClears L (lift z i j))
    (ho : ∀ i j, IdealClears dout (out i j))
    (hi : ∀ i j, IdealClears din (input i j))
    (hl : ∀ u, (words u).length ≤ n) :
    let op := fun z => pol z * right.map (C : F →+* MvPolynomial (FinalParam I J S) F) +
      (lift z).map (C : F →+* MvPolynomial (FinalParam I J S) F)
    let den := dout * ((D*E*L)^n * din)
    den ≠ ⊥ ∧
    normalizedLogNorm den = normalizedLogNorm dout +
      (n * (normalizedLogNorm D + normalizedLogNorm E + normalizedLogNorm L) + normalizedLogNorm din) ∧
    ∀ l k, gridIdealClear den
      (sliceMatrix (fun z => (op z).map (rename signedSlot)) words
        (manyScalarPolynomial F S (SignedSlot I J S) w Sum.inr • out.map C) (input.map C) l k) := by
  intro op den
  have h : D*E*L ≠ ⊥ := mul_ne_zero (mul_ne_zero hD hE) hL
  refine ⟨mul_ne_zero hdo (mul_ne_zero (pow_ne_zero _ h) hdi),?_,
    signedSlot_slice_ideal w op words out input
      (fun z => signed_pair_corrected_ideal signedSlot (pol z) right (lift z) (hop z) hr (hlift z)) ho hi hl⟩
  have add (A B : Ideal (𝓞 F)) (ha : A ≠ ⊥) (hb : B ≠ ⊥) :
      normalizedLogNorm (A * B) = normalizedLogNorm A + normalizedLogNorm B := by
    have hn {G : Ideal (𝓞 F)} (hg : G ≠ ⊥) : (Ideal.absNorm G : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hg)
    unfold normalizedLogNorm
    rw [map_mul,Nat.cast_mul,Real.log_mul (hn ha) (hn hb),add_div]
  unfold den
  rw [signedSliceNorm h hdo hdi,add _ _ (mul_ne_zero hD hE) hL,add _ _ hD hE]
#print axioms signed_lifted_ideal
end Q484.JointCrystal
