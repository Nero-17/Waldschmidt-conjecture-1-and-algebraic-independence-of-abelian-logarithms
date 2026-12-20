import Q484.HeightFull.ChosenSignedPsiFixedIdeal
import Q484.HeightFull.ChosenSignedFixedSplit
import Q484.HeightFull.ChosenSignedFieldEnvelope
namespace Q484.Signed.Direct
open Q484.Smooth Q484.Arch Q484.Crystal Q484.HeightGrid Q484.Mixed Q484.Local Q484.JointCrystal MvPolynomial
open Q484.Tensor Q484.Readout Q484.PositiveSection Q484.CrystalFull NumberField
open scoped Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {ι I J₀ C₀ F Y W V Z : Type} [NormedField F] [NumberField F] [Fintype (Col I J₀)] [DecidableEq (Col I J₀)]
    [Fintype ι] [Fintype I] [Fintype J₀] [Fintype C₀] [DecidableEq Y] [Fintype Y] {n : ℕ}

theorem finalJetManyPsi_split_ideal (curve : I → C₀) (u₀ : C₀) (n₀ : ℕ)
    (row col : J₀ → I) (χ q₀ : I → MvPolynomial (FinalParam I J₀ C₀) F)
    (label : ι → I ⊕ Fin 2) (e : Fin n ≃ Col I J₀) (c : ι → F)
    (z : Y → ι × Fin 3 → F) (Ψ : Z → MvPolynomial (MarkIndex I J₀ ⊕ (ι × Fin 3) ⊕ Unit ⊕ (J₀ × Bool)) F)
    (f : Z → ((MarkIndex I J₀ ⊕ (ι × Fin 3) ⊕ Unit ⊕ (J₀ × Bool)) →₀ ℕ) → MvPolynomial (ι × Fin 3) F)
    (scalar : Y → F) (tor : Y → J₀ → Fˣ)
    (shift J d deg b₀ den : ℕ) (cost coeffBound : ℝ)
    (hdeg : ∀ u, (Ψ u).totalDegree ≤ deg)
    (hd : ∀ u l, l ∈ (Ψ u).support → (f u l).totalDegree ≤ d)
    (hden : 0 < den)
    (hint : ∀ u l, l ∈ (Ψ u).support → C (den:F)*f u l ∈ jetIntegral _ (integralClosure ℤ F).toSubring)
    (hcoef : ∀ (σ : F →ₐ[ℚ] ℂ) u l, l ∈ (Ψ u).support → ‖σ ((Ψ u).coeff l)‖ ≤ coeffBound)
    (hlog : ∀ (σ : F →ₐ[ℚ] ℂ) u l, l ∈ (Ψ u).support →
      Real.log (max 1 (simplexMass (MvPolynomial.map σ.toRingHom (C (den:F)*f u l)))) ≤
      Real.log b₀ + Real.log (max 1 (simplexMass (MvPolynomial.map σ.toRingHom
        (monomial (finalJetPsiEll l) ((Ψ u).coeff l))))) + 2*cost)
    (hχ : ∀ i, (χ i).totalDegree ≤ 1) (hq : ∀ i, (q₀ i).totalDegree ≤ 1)
    {dc dz : ℕ} {Cmax Zmax : ℝ}
    (hdc : dc ≠ 0) (hdz : 0 < dz) (hcm : 0 ≤ Cmax)
    (hc : ∀ i, IdealClears (Ideal.span {(dc : 𝓞 F)}) (c i))
    (hc' : ∀ (σ : F →ₐ[ℚ] ℂ) i, ‖σ (c i)‖ ≤ Cmax)
    (hz : ∀ y i, IsIntegral ℤ ((dz:F)*z y (i,0)) ∧
      IsIntegral ℤ ((dz:F)*z y (i,1)) ∧ IsIntegral ℤ ((dz:F)*z y (i,2)))
    (hz' : ∀ (σ : F →+* ℂ) y i, ‖σ (z y i)‖ ≤ Zmax)
    {D : Ideal (𝓞 F)} (hχD : ∀ i, gridIdealClear D (χ i))
    (hqD : ∀ i, gridIdealClear D (q₀ i)) (hD : D ≠ ⊥)
    {N : ℕ} (a : Y → ℕ) (hN : 0 < N) (hx : ∀ y, scalar y = (a y : F)/(N:F))
    {ord : ℕ} (ho' : ord ≠ 0) (ht : ∀ y j, (tor y j : F)^ord = 1)
    (w len : ℕ)
    (c₀ : Fin 2 → F) (q : Z → MvPolynomial (ChosenGenerator I J₀) F)
    (m : Z → ChosenGenerator I J₀ →₀ ℕ) (z₀ : Y → Fin 2 × Fin 3 → F)
    (d₀ : ℕ) (B₀ M₀ : ℝ) {den₀ N₀ : ℕ} (hden₀ : den₀ ≠ 0) (hN₀ : 0 < N₀)
    (hc₀ : ∀ j, ∃ w : 𝓞 F, (den₀:F)*c₀ j = algebraMap (𝓞 F) F w)
    (hB₀ : ∀ σ : F →ₐ[ℚ] ℂ, ∀ j, ‖σ (c₀ j)‖ ≤ B₀)
    (hd₀ : ∀ u, (q u).totalDegree ≤ d₀) (hm : ∀ u, m u ∈ (q u).support)
    (hz₀ : ∀ y i, IsIntegral ℤ (((12*N₀^4:ℕ):F)*z₀ y (i,0)) ∧
      IsIntegral ℤ (((12*N₀^4:ℕ):F)*z₀ y (i,1)) ∧ IsIntegral ℤ (((12*N₀^4:ℕ):F)*z₀ y (i,2)))
    (hM₀ : ∀ (σ : F →+* ℂ) y i, ‖σ (z₀ y i)‖ ≤ M₀)
    (right : Matrix (JetIndex n J × Y) (JetIndex n J × Y) F)
    (lift : Z → Matrix (JetIndex n J × Y) (JetIndex n J × Y) F)
    (words : W → List Z)
    (out : Matrix V (JetIndex n J × Y) F) (input : Matrix (JetIndex n J × Y) V F)
    {dr dl dout din : Ideal (𝓞 F)} (hr : dr ≠ ⊥) (hl : dl ≠ ⊥) (hdo : dout ≠ ⊥) (hdi : din ≠ ⊥)
    (hright : ∀ i j, IdealClears dr (right i j)) (hlift : ∀ u i j, IdealClears dl (lift u i j))
    (ho : ∀ i j, IdealClears dout (out i j)) (hi : ∀ i j, IdealClears din (input i j))
    (hlen : ∀ u, (words u).length ≤ len) :
    let G := Real.log dc + Real.log (max 1 ((6+Cmax)*(2*(1+(n₀:ℝ)))))
    let R := Real.log dz + Real.log (max 1 Zmax)
    let B₁ := fun u => productJet J (fun y k =>
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k)
        (aeval (finalJetFixedFamily e (z₀ y) c₀) (psiFixedPoly F (m u))))
    ∃ db : Ideal (𝓞 F), db ≠ ⊥ ∧ normalizedLogNorm db ≤
      zeroWordHeight (Fin 2 × Fin 3) n J d₀ 2 0 (Real.log den₀ + Real.log (max 1 (7+B₀))) +
      (Real.log ((12*N₀^4:ℕ):ℝ) + Real.log (max 1 M₀)) * ↑(d₀ + J*2) +
      Real.log (((↑(d₀ + J*2) : ℝ) + 1)^Fintype.card (Fin 2 × Fin 3)) ∧
    let s := fun u => (Ψ u).support
    let power := fun _ : Z => @finalJetPsiScalar (MarkIndex I J₀) (ι × Fin 3) J₀
    let expo := fun _ : Z => @finalJetPsiWeight (MarkIndex I J₀) (ι × Fin 3) J₀
    let factor := fun (_ : Z) (l : (MarkIndex I J₀ ⊕ (ι × Fin 3) ⊕ Unit ⊕ (J₀ × Bool)) →₀ ℕ) =>
      rename (Sum.inl : MarkIndex I J₀ → FinalParam I J₀ C₀) (monomial (finalJetPsiMark l) (1:F))
    let H := Real.exp (Real.log b₀ + Real.log (max 1 coeffBound) + 2*cost)
    let P := fun u => Matrix.of fun a b : JetIndex n J × Y =>
      finalJetTranslate shift (∑ l ∈ s u, factor u l * productJet J (fun y =>
        jetConvolution (finalJetPolynomial curve u₀ n₀ row col χ q₀ label e c (z y) (f u l))
          (finalJetExtra e (scalar y) (power u l) (finalJetTorusPolynomial curve u₀ n₀ row col χ q₀ e (expo u l) (tor y)))) a b)
    let op := fun u => P u * (B₁ u).map (C : F →+* MvPolynomial (FinalParam I J₀ C₀) F) * right.map (C : F →+* MvPolynomial (FinalParam I J₀ C₀) F) +
      (lift u).map (C : F →+* MvPolynomial (FinalParam I J₀ C₀) F)
    ∃ B : Ideal (𝓞 F), B ≠ ⊥ ∧
      normalizedLogNorm B ≤ finalJetPrice (FinalParam I J₀ C₀) ι n J d (Real.log den + Real.log (max 1 H)) G R ∧
      let common := (1 : Ideal (𝓞 F)) * (B * (Ideal.span {((N^deg : ℕ) : 𝓞 F)} * (1 * (D ^ J * factorialIdeal J))))
      let den := dout * ((common*db*dr*dl)^len * din)
      den ≠ ⊥ ∧ normalizedLogNorm den = normalizedLogNorm dout +
        (len * (normalizedLogNorm (common*db) + normalizedLogNorm dr + normalizedLogNorm dl) + normalizedLogNorm din) ∧
      ∀ l k, gridIdealClear den
        (sliceMatrix (fun u => (op u).map (rename signedSlot)) words
          (manyScalarPolynomial F C₀ (SignedSlot I J₀ C₀) w Sum.inr • out.map C) (input.map C) l k) := by
  intro G R B₁
  obtain ⟨db,hb,hprice,hb₁⟩ := (finalJetFixed_split_cost e c₀ q m z₀ J d₀ B₀ M₀ hden₀ hN₀
    hc₀ hB₀ hd₀ hm hz₀ hM₀).2
  exact ⟨db,hb,hprice,finalJetManyPsi_fixed_lifted_ideal curve u₀ n₀ row col χ q₀ label e c z Ψ f
    scalar tor shift J d deg b₀ den cost coeffBound G R hdeg hd hden hint hcoef hlog hχ hq
    (finalJetField_uniform_envelope curve u₀ n₀ row col χ q₀ label e c hdc hcm hc hc')
    (signed_point_envelope z hdz hz Zmax hz') hχD hqD hD a hN hx ho' ht w len B₁ hb hb₁ right lift words
    out input hr hl hdo hdi hright hlift ho hi hlen⟩
#print axioms finalJetManyPsi_split_ideal
end Q484.Signed.Direct
