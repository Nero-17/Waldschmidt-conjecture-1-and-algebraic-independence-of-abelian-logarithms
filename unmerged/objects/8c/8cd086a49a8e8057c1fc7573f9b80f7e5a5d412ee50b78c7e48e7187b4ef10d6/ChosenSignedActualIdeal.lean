import Q484.SignedFull.DirectFinalJetManyIdeal
import Q484.HeightFull.ChosenSignedSliceIdeal
import Q484.Readout.JetLogCost
namespace Q484.Signed.Direct
open Q484.Crystal Q484.Mixed Q484.Local Q484.Readout Q484.PositiveSection MvPolynomial NumberField
open Q484.HeightGrid Q484.Smooth Q484.JointCrystal Q484.Arch Q484.Tensor
noncomputable section
set_option maxHeartbeats 700000
variable {Y U F : Type} [Field F] [NumberField F] [DecidableEq Y]

variable {ι I J₀ C₀ : Type} [Fintype (Col I J₀)] [DecidableEq (Col I J₀)] {n : ℕ}
    [Fintype ι] [Fintype I] [Fintype J₀] [Fintype C₀]
    (curve : I → C₀) (u₀ : C₀) (n₀ : ℕ) (row col : J₀ → I)
    (χ q₀ : I → MvPolynomial (FinalParam I J₀ C₀) F)
    (label : ι → I ⊕ Fin 2) (e : Fin n ≃ Col I J₀) (c : ι → F)
    (z : Y → ι × Fin 3 → F) (f : U → MvPolynomial (ι × Fin 3) F)


theorem finalJetMany_slice_ideal (L J : ℕ) {d : ℕ} {H G R : ℝ}
    (hd : ∀ u, (f u).totalDegree ≤ d) (hχ : ∀ i, (χ i).totalDegree ≤ 1)
    (hq : ∀ i, (q₀ i).totalDegree ≤ 1)
    (hf : jointEnvelope (K := F) (fun a => ∃ u m,
      (rename (Sum.inl (β := FinalParam I J₀ C₀)) (f u)).coeff m = a) H)
    (hw : jointEnvelope (K := F) (fun a => ∃ i j m,
      (finalJetField curve u₀ n₀ row col χ q₀ label e c i j).coeff m = a) G)
    (hz : jointEnvelope (K := F) (fun a => ∃ y i, z y i = a) R)

    {D E : Ideal (𝓞 F)} (hχD : ∀ i, gridIdealClear D (χ i))
    (hqD : ∀ i, gridIdealClear D (q₀ i))
    (scalar : U → Y → 𝓞 F) (power : U → ℕ) (expo : U → J₀ → ℤ)
    (tor : U → Y → J₀ → Fˣ)
    (htor : ∀ u y, IdealClears E (∏ t, (tor u y t : F)^expo u t)) 
    (hD : D ≠ ⊥) (hE : E ≠ ⊥)
    [Fintype Y] {W X₀ : Type} (w len : ℕ) (words : W → List U)
    (out : Matrix X₀ (JetIndex n J × Y) F) (input : Matrix (JetIndex n J × Y) X₀ F)
    {dout din : Ideal (𝓞 F)} (hdo : dout ≠ ⊥) (hdi : din ≠ ⊥)
    (ho : ∀ i j, IdealClears dout (out i j)) (hi : ∀ i j, IdealClears din (input i j))
    (hl : ∀ u, (words u).length ≤ len) :
    let op := fun u => (productJet J (fun y =>
      jetConvolution (fun m => finalJetPolynomial curve u₀ n₀ row col χ q₀ label e c (z y) (f u) m)
        (finalJetExtra e (algebraMap (𝓞 F) F (scalar u y)) (power u)
          (finalJetTorusPolynomial curve u₀ n₀ row col χ q₀ e (expo u) (tor u y))))).map (finalJetTranslate L)
    let price := finalJetPrice (FinalParam I J₀ C₀) ι n J d H G R +
      (normalizedLogNorm E + (J * normalizedLogNorm D + Real.log (J.factorial : ℝ)))
    ∃ A : Ideal (𝓞 F), A ≠ ⊥ ∧ normalizedLogNorm A ≤ price ∧
      (∀ u i j, gridIdealClear A (rename signedSlot (op u i j))) ∧
      dout * (A^len * din) ≠ ⊥ ∧
      normalizedLogNorm (dout * (A^len * din)) ≤
        normalizedLogNorm dout + (len * price + normalizedLogNorm din) ∧
      ∀ l k, gridIdealClear (dout * (A^len * din))
        (sliceMatrix (fun u => (op u).map (rename signedSlot)) words
          (manyScalarPolynomial F C₀ (SignedSlot I J₀ C₀) w Sum.inr • out.map C) (input.map C) l k) := by
  intro op price
  obtain ⟨B,hB,hcost,clear⟩ := finalJetMany_ideal curve u₀ n₀ row col χ q₀ label e c z f
    L J hd hχ hq hf hw hz hχD hqD scalar power expo tor htor
  have hf₀ : factorialIdeal (F := F) J ≠ ⊥ := natCast_span_ne_bot (Nat.factorial_pos J)
  let A := B * (E * (D ^ J * factorialIdeal J))
  have hA : A ≠ ⊥ := mul_ne_zero hB (mul_ne_zero hE (mul_ne_zero (pow_ne_zero _ hD) hf₀))
  have hden : normalizedLogNorm A ≤ price := by
    have h₁ : E * (D ^ J * factorialIdeal J) ≠ ⊥ :=
      mul_ne_zero hE (mul_ne_zero (pow_ne_zero _ hD) hf₀)
    have h₂ := signedSliceNorm (D:=E * (D ^ J * factorialIdeal J)) h₁ hB
      (show (1 : Ideal (𝓞 F)) ≠ ⊥ from one_ne_zero) 1
    simp only [pow_one,mul_one,Nat.cast_one,one_mul] at h₂
    have hone : normalizedLogNorm (1 : Ideal (𝓞 F)) = 0 := by simp [normalizedLogNorm]
    rw [hone,add_zero,signedSliceNorm hD hE hf₀ J,factorialIdeal,normalizedLogNorm_natCast] at h₂
    exact h₂.le.trans (add_le_add hcost le_rfl)
  refine ⟨A,hA,hden,clear,mul_ne_zero hdo (mul_ne_zero (pow_ne_zero _ hA) hdi),?_,
    signedSlot_slice_ideal w op words out input clear ho hi hl⟩
  rw [signedSliceNorm hA hdo hdi]
  exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left hden (Nat.cast_nonneg _)) le_rfl)

#print axioms finalJetMany_slice_ideal
end
end Q484.Signed.Direct
