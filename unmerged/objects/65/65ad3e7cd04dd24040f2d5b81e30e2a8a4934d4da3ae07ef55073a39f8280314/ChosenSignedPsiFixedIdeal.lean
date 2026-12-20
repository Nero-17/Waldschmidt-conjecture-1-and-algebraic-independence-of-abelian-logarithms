import Q484.HeightFull.ChosenSignedWeightedRationalIdeal
import Q484.HeightFull.ChosenSignedPsiTransport
import Q484.SignedFull.DirectFinalJetPsiEval
import Q484.Local.LiftEnvelope
import Q484.CrystalFull.JetHeight
namespace Q484.Signed.Direct
open Q484.Smooth Q484.Arch Q484.Crystal Q484.HeightGrid Q484.Mixed Q484.Local Q484.JointCrystal MvPolynomial
open Q484.Tensor Q484.Readout Q484.PositiveSection Q484.CrystalFull NumberField
open scoped Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

private theorem psi_fixed_top {F : Type} [Field F] [NumberField F] {x : F}
    (h : IsIntegral ℤ x) : IdealClears (1 : Ideal (𝓞 F)) x := by
  intro a _
  let b : 𝓞 F := ⟨x,h⟩
  exact ⟨a * b, by rw [map_mul]; rfl⟩

variable {ι I J₀ C₀ F Y W V Z : Type} [Field F] [NumberField F] [Fintype (Col I J₀)] [DecidableEq (Col I J₀)]
    [Fintype ι] [Fintype I] [Fintype J₀] [Fintype C₀] [DecidableEq Y] [Fintype Y] {n : ℕ}

theorem finalJetManyPsi_fixed_lifted_ideal (curve : I → C₀) (u₀ : C₀) (n₀ : ℕ)
    (row col : J₀ → I) (χ q₀ : I → MvPolynomial (FinalParam I J₀ C₀) F)
    (label : ι → I ⊕ Fin 2) (e : Fin n ≃ Col I J₀) (c : ι → F)
    (z : Y → ι × Fin 3 → F) (Ψ : Z → MvPolynomial (MarkIndex I J₀ ⊕ (ι × Fin 3) ⊕ Unit ⊕ (J₀ × Bool)) F)
    (f : Z → ((MarkIndex I J₀ ⊕ (ι × Fin 3) ⊕ Unit ⊕ (J₀ × Bool)) →₀ ℕ) → MvPolynomial (ι × Fin 3) F)
    (scalar : Y → F) (tor : Y → J₀ → Fˣ)
    (shift J d deg b₀ den : ℕ) (cost coeffBound G R : ℝ)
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
    (hw : jointEnvelope (K := F) (fun a => ∃ i j m,
      (finalJetField curve u₀ n₀ row col χ q₀ label e c i j).coeff m = a) G)
    (hz : jointEnvelope (K := F) (fun a => ∃ y i, z y i = a) R)
    {D : Ideal (𝓞 F)} (hχD : ∀ i, gridIdealClear D (χ i))
    (hqD : ∀ i, gridIdealClear D (q₀ i)) (hD : D ≠ ⊥)
    {N : ℕ} (a : Y → ℕ) (hN : 0 < N) (hx : ∀ y, scalar y = (a y : F)/(N:F))
    {ord : ℕ} (ho' : ord ≠ 0) (ht : ∀ y j, (tor y j : F)^ord = 1)
    (w len : ℕ)
    (B₁ : Z → Matrix (JetIndex n J × Y) (JetIndex n J × Y) F)
    {db : Ideal (𝓞 F)} (hb : db ≠ ⊥) (hb₁ : ∀ u i j, IdealClears db (B₁ u i j))
    (right : Matrix (JetIndex n J × Y) (JetIndex n J × Y) F)
    (lift : Z → Matrix (JetIndex n J × Y) (JetIndex n J × Y) F)
    (words : W → List Z)
    (out : Matrix V (JetIndex n J × Y) F) (input : Matrix (JetIndex n J × Y) V F)
    {dr dl dout din : Ideal (𝓞 F)} (hr : dr ≠ ⊥) (hl : dl ≠ ⊥) (hdo : dout ≠ ⊥) (hdi : din ≠ ⊥)
    (hright : ∀ i j, IdealClears dr (right i j)) (hlift : ∀ u i j, IdealClears dl (lift u i j))
    (ho : ∀ i j, IdealClears dout (out i j)) (hi : ∀ i j, IdealClears din (input i j))
    (hlen : ∀ u, (words u).length ≤ len) :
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
  intro s power expo factor H P op
  have hf : jointEnvelope (K := F) (fun a => ∃ u l, l ∈ s u ∧ ∃ m,
      (rename (Sum.inl (β := FinalParam I J₀ C₀)) (f u l)).coeff m = a)
      (Real.log den + Real.log (max 1 H)) := by
    apply principal_joint_envelope _ den hden.ne' H
    · rintro _ ⟨u,l,hl,m,rfl⟩
      apply idealClears_natCast
      by_cases h : (rename (Sum.inl (β := FinalParam I J₀ C₀)) (f u l)).coeff m = 0
      · rw [h,mul_zero]; exact zero_mem _
      obtain ⟨k,rfl,_⟩ := coeff_rename_ne_zero _ _ _ h
      rw [coeff_rename_mapDomain _ Sum.inl_injective, ← coeff_C_mul]
      exact hint u l hl k
    · rintro _ ⟨u,l,hl,m,rfl⟩ ψ
      by_cases h : (rename (Sum.inl (β := FinalParam I J₀ C₀)) (f u l)).coeff m = 0
      · rw [h,map_zero,norm_zero]; exact (Real.exp_pos _).le
      obtain ⟨k,rfl,hk⟩ := coeff_rename_ne_zero _ _ _ h
      rw [coeff_rename_mapDomain _ Sum.inl_injective]
      refine le_trans ?_ (signed_psi_transport_mass ψ.toRatAlgHom (f u l) (finalJetPsiEll l)
        ((Ψ u).coeff l) hden (hcoef _ u l hl) (hlog _ u l hl))
      unfold nodeMass
      simp only [Nat.cast_one,one_pow,Finset.prod_const_one,mul_one]
      exact Finset.single_le_sum (fun _ _ => norm_nonneg _) (mem_support_iff.mpr hk)
  suffices aux : ∃ B : Ideal (𝓞 F), B ≠ ⊥ ∧
      normalizedLogNorm B ≤ finalJetPrice (FinalParam I J₀ C₀) ι n J d (Real.log den + Real.log (max 1 H)) G R ∧
      ∀ u i j, gridIdealClear ((1 : Ideal (𝓞 F)) * (B * (Ideal.span {((N^deg : ℕ) : 𝓞 F)} * (1 * (D ^ J * factorialIdeal J)))))
        (rename signedSlot (P u i j)) by
    obtain ⟨B,hB,hcost,clear⟩ := aux
    refine ⟨B,hB,hcost,?_⟩
    intro common den₀
    have hf₀ : factorialIdeal (F := F) J ≠ ⊥ := natCast_span_ne_bot (Nat.factorial_pos J)
    have hn : Ideal.span {((N^deg : ℕ) : 𝓞 F)} ≠ ⊥ := natCast_span_ne_bot (pow_pos hN deg)
    have hc : common ≠ ⊥ :=
      mul_ne_zero one_ne_zero (mul_ne_zero hB (mul_ne_zero hn
        (mul_ne_zero one_ne_zero (mul_ne_zero (pow_ne_zero _ hD) hf₀))))
    refine signed_lifted_ideal w (fun u => P u * (B₁ u).map (C : F →+* MvPolynomial (FinalParam I J₀ C₀) F))
      right lift words out input (mul_ne_zero hc hb) hr hl hdo hdi ?_ hright hlift ho hi hlen
    intro u i j
    simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul, rename_C]
    exact gridIdealClear.sum _ _ _ fun k _ => (clear u i k).mul (gridIdealClear.of_scalar (hb₁ u k j))
  refine finalJetManyWeighted_rational_ideal curve u₀ n₀ row col χ q₀ label e c z s f
    shift J hd hχ hq hf hw hz hχD hqD (fun _ => scalar) power expo (fun _ => tor)
    (E:=1) ?_ factor (A:=1) ?_ N deg ?_ ?_
  · intro u l _ y
    apply psi_fixed_top
    apply IsIntegral.of_pow (n:=ord) (Nat.pos_of_ne_zero ho')
    rw [← Finset.prod_pow]
    have he (j : J₀) : ((tor y j : F)^expo u l j)^ord = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ht, one_zpow]
    simp only [he,Finset.prod_const_one,isIntegral_one]
  · intro u l _ m
    unfold factor
    by_cases h : (rename (Sum.inl : MarkIndex I J₀ → FinalParam I J₀ C₀)
        (monomial (finalJetPsiMark l) (1:F))).coeff m = 0
    · rw [h]; exact psi_fixed_top isIntegral_zero
    obtain ⟨k,rfl,_⟩ := coeff_rename_ne_zero _ _ _ h
    rw [coeff_rename_mapDomain _ Sum.inl_injective,coeff_monomial]
    split
    · exact psi_fixed_top isIntegral_one
    · exact psi_fixed_top isIntegral_zero
  · intro u y
    rw [hx, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]
    exact (integralClosure ℤ F).natCast_mem _
  · intro u l hl
    unfold power finalJetPsiScalar
    refine le_trans ?_ ((le_totalDegree hl).trans (hdeg u))
    by_cases h : l (.inr (.inr (.inl ()))) = 0
    · rw [h]; exact Nat.zero_le _
    exact Finset.single_le_sum (f:=fun j => l j) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr h)
#print axioms finalJetManyPsi_fixed_lifted_ideal
end Q484.Signed.Direct




