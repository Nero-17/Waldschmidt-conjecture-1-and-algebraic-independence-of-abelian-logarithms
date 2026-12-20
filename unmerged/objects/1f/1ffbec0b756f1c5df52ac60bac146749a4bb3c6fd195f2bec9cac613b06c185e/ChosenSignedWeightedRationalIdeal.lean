import Q484.SignedFull.DirectFinalJetScalarRationalIdeal
import Q484.HeightFull.ChosenSignedLiftedIdeal
import Q484.Readout.JetLogCost
namespace Q484.Signed.Direct
open Q484.Crystal Q484.Mixed Q484.Local Q484.Readout Q484.PositiveSection MvPolynomial NumberField
open Q484.HeightGrid Q484.Smooth Q484.JointCrystal Q484.Arch Q484.Tensor
noncomputable section
set_option maxHeartbeats 4000000
variable {Y U Λ F : Type} [Field F] [NumberField F] [DecidableEq Y]

variable {ι I J₀ C₀ : Type} [Fintype (Col I J₀)] [DecidableEq (Col I J₀)] {n : ℕ}
    [Fintype ι] [Fintype I] [Fintype J₀] [Fintype C₀]
    (curve : I → C₀) (u₀ : C₀) (n₀ : ℕ) (row col : J₀ → I)
    (χ q₀ : I → MvPolynomial (FinalParam I J₀ C₀) F)
    (label : ι → I ⊕ Fin 2) (e : Fin n ≃ Col I J₀) (c : ι → F)
    (z : Y → ι × Fin 3 → F) (s : U → Finset Λ) (f : U → Λ → MvPolynomial (ι × Fin 3) F)


theorem finalJetManyWeighted_rational_lifted_ideal (L J : ℕ) {d : ℕ} {H G R : ℝ}
    (hd : ∀ u, ∀ l ∈ s u, (f u l).totalDegree ≤ d) (hχ : ∀ i, (χ i).totalDegree ≤ 1)
    (hq : ∀ i, (q₀ i).totalDegree ≤ 1)
    (hf : jointEnvelope (K := F) (fun a => ∃ u l, l ∈ s u ∧ ∃ m,
      (rename (Sum.inl (β := FinalParam I J₀ C₀)) (f u l)).coeff m = a) H)
    (hw : jointEnvelope (K := F) (fun a => ∃ i j m,
      (finalJetField curve u₀ n₀ row col χ q₀ label e c i j).coeff m = a) G)
    (hz : jointEnvelope (K := F) (fun a => ∃ y i, z y i = a) R)

    {D E : Ideal (𝓞 F)} (hχD : ∀ i, gridIdealClear D (χ i))
    (hqD : ∀ i, gridIdealClear D (q₀ i))
    (scalar : U → Y → F) (power : U → Λ → ℕ) (expo : U → Λ → J₀ → ℤ)
    (tor : U → Y → J₀ → Fˣ)
    (htor : ∀ u, ∀ l ∈ s u, ∀ y, IdealClears E (∏ t, (tor u y t : F)^expo u l t))
    {A : Ideal (𝓞 F)} (factor : U → Λ → MvPolynomial (FinalParam I J₀ C₀) F)
    (hfactor : ∀ u, ∀ l ∈ s u, gridIdealClear A (factor u l)) 
    (N M : ℕ) (hscalar : ∀ u y, (N:F) * scalar u y ∈ (integralClosure ℤ F).toSubring)
    (hpower : ∀ u, ∀ l ∈ s u, power u l ≤ M) (hN : 0 < N)
    (hA : A ≠ ⊥) (hD : D ≠ ⊥) (hE : E ≠ ⊥)
    [Fintype Y] {W X₀ : Type} (w len : ℕ)
    (right : Matrix (JetIndex n J × Y) (JetIndex n J × Y) F)
    (lift : U → Matrix (JetIndex n J × Y) (JetIndex n J × Y) F)
    (words : W → List U)
    (out : Matrix X₀ (JetIndex n J × Y) F) (input : Matrix (JetIndex n J × Y) X₀ F)
    {dr dl dout din : Ideal (𝓞 F)} (hr : dr ≠ ⊥) (hl : dl ≠ ⊥) (hdo : dout ≠ ⊥) (hdi : din ≠ ⊥)
    (hright : ∀ i j, IdealClears dr (right i j)) (hlift : ∀ u i j, IdealClears dl (lift u i j))
    (ho : ∀ i j, IdealClears dout (out i j)) (hi : ∀ i j, IdealClears din (input i j))
    (hlen : ∀ u, (words u).length ≤ len) :
    let pol : U → Matrix (JetIndex n J × Y) (JetIndex n J × Y) (MvPolynomial (FinalParam I J₀ C₀) F) :=
      fun u i j => finalJetTranslate L (∑ l ∈ s u, factor u l * productJet J (fun y =>
          jetConvolution (fun m => finalJetPolynomial curve u₀ n₀ row col χ q₀ label e c (z y) (f u l) m)
            (finalJetExtra e (scalar u y) (power u l)
              (finalJetTorusPolynomial curve u₀ n₀ row col χ q₀ e (expo u l) (tor u y)))) i j)
    let op := fun u => pol u * right.map (C : F →+* MvPolynomial (FinalParam I J₀ C₀) F) +
      (lift u).map (C : F →+* MvPolynomial (FinalParam I J₀ C₀) F)
    ∃ B : Ideal (𝓞 F), B ≠ ⊥ ∧
      normalizedLogNorm B ≤ finalJetPrice (FinalParam I J₀ C₀) ι n J d H G R ∧
      let common := A * (B * (Ideal.span {((N^M : ℕ) : 𝓞 F)} * (E * (D ^ J * factorialIdeal J))))
      let den := dout * ((common*dr*dl)^len * din)
      den ≠ ⊥ ∧ normalizedLogNorm den = normalizedLogNorm dout +
        (len * (normalizedLogNorm common + normalizedLogNorm dr + normalizedLogNorm dl) + normalizedLogNorm din) ∧
      ∀ l k, gridIdealClear den
        (sliceMatrix (fun u => (op u).map (rename signedSlot)) words
          (manyScalarPolynomial F C₀ (SignedSlot I J₀ C₀) w Sum.inr • out.map C) (input.map C) l k) := by
  intro pol op
  obtain ⟨B,hB,hcost,clear⟩ := finalJetManyWeighted_rational_ideal curve u₀ n₀ row col χ q₀ label e c z s f
    L J hd hχ hq hf hw hz hχD hqD scalar power expo tor htor factor hfactor N M hscalar hpower
  refine ⟨B,hB,hcost,?_⟩
  intro common den
  have hf₀ : factorialIdeal (F := F) J ≠ ⊥ := natCast_span_ne_bot (Nat.factorial_pos J)
  have hn : Ideal.span {((N^M : ℕ) : 𝓞 F)} ≠ ⊥ := natCast_span_ne_bot (pow_pos hN M)
  have hc : common ≠ ⊥ :=
    mul_ne_zero hA (mul_ne_zero hB (mul_ne_zero hn (mul_ne_zero hE (mul_ne_zero (pow_ne_zero _ hD) hf₀))))
  exact signed_lifted_ideal w pol right lift words out input hc hr hl hdo hdi clear hright hlift ho hi hlen
#print axioms finalJetManyWeighted_rational_lifted_ideal
end
end Q484.Signed.Direct

