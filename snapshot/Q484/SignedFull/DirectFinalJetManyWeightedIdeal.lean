import Q484.SignedFull.DirectFinalJetManyIdeal
namespace Q484.Signed.Direct
open Q484.Crystal Q484.Mixed Q484.Local Q484.Readout Q484.PositiveSection MvPolynomial NumberField
open Q484.HeightGrid Q484.Smooth Q484.JointCrystal Q484.Arch Q484.Tensor
noncomputable section
set_option maxHeartbeats 700000
variable {Y U Λ F : Type} [Field F] [NumberField F] [DecidableEq Y]

variable {ι I J₀ C₀ : Type} [Fintype (Col I J₀)] [DecidableEq (Col I J₀)] {n : ℕ}
    [Fintype ι] [Fintype I] [Fintype J₀] [Fintype C₀]
    (curve : I → C₀) (u₀ : C₀) (n₀ : ℕ) (row col : J₀ → I)
    (χ q₀ : I → MvPolynomial (FinalParam I J₀ C₀) F)
    (label : ι → I ⊕ Fin 2) (e : Fin n ≃ Col I J₀) (c : ι → F)
    (z : Y → ι × Fin 3 → F) (s : U → Finset Λ) (f : U → Λ → MvPolynomial (ι × Fin 3) F)


theorem finalJetManyWeighted_ideal (L J : ℕ) {d : ℕ} {H G R : ℝ}
    (hd : ∀ u, ∀ l ∈ s u, (f u l).totalDegree ≤ d) (hχ : ∀ i, (χ i).totalDegree ≤ 1)
    (hq : ∀ i, (q₀ i).totalDegree ≤ 1)
    (hf : jointEnvelope (K := F) (fun a => ∃ u l, l ∈ s u ∧ ∃ m,
      (rename (Sum.inl (β := FinalParam I J₀ C₀)) (f u l)).coeff m = a) H)
    (hw : jointEnvelope (K := F) (fun a => ∃ i j m,
      (finalJetField curve u₀ n₀ row col χ q₀ label e c i j).coeff m = a) G)
    (hz : jointEnvelope (K := F) (fun a => ∃ y i, z y i = a) R)

    {D E : Ideal (𝓞 F)} (hχD : ∀ i, gridIdealClear D (χ i))
    (hqD : ∀ i, gridIdealClear D (q₀ i))
    (scalar : U → Y → 𝓞 F) (power : U → Λ → ℕ) (expo : U → Λ → J₀ → ℤ)
    (tor : U → Y → J₀ → Fˣ)
    (htor : ∀ u, ∀ l ∈ s u, ∀ y, IdealClears E (∏ t, (tor u y t : F)^expo u l t))
    {A : Ideal (𝓞 F)} (factor : U → Λ → MvPolynomial (FinalParam I J₀ C₀) F)
    (hfactor : ∀ u, ∀ l ∈ s u, gridIdealClear A (factor u l)) :
    ∃ B : Ideal (𝓞 F), B ≠ ⊥ ∧
      normalizedLogNorm B ≤ finalJetPrice (FinalParam I J₀ C₀) ι n J d H G R ∧
      ∀ u i j, gridIdealClear (A * (B * (E * (D ^ J * factorialIdeal J))))
        (rename signedSlot (finalJetTranslate L (∑ l ∈ s u, factor u l * productJet J (fun y =>
          jetConvolution (fun m => finalJetPolynomial curve u₀ n₀ row col χ q₀ label e c (z y) (f u l) m)
            (finalJetExtra e (algebraMap (𝓞 F) F (scalar u y)) (power u l)
              (finalJetTorusPolynomial curve u₀ n₀ row col χ q₀ e (expo u l) (tor u y)))) i j))) := by
  let T := (u : U) × ↥(s u)
  obtain ⟨B,hB,hcost,clear⟩ := finalJetMany_ideal curve u₀ n₀ row col χ q₀ label e c z
    (fun t : T => f t.1 t.2.val) L J (fun t => hd t.1 t.2.val t.2.property) hχ hq
    (hf.mono (by rintro _ ⟨t,m,rfl⟩; exact ⟨t.1,t.2.val,t.2.property,m,rfl⟩) le_rfl)
    hw hz hχD hqD (fun t => scalar t.1) (fun t => power t.1 t.2.val)
    (fun t => expo t.1 t.2.val) (fun t => tor t.1) (fun t => htor t.1 t.2.val t.2.property)
  refine ⟨B,hB,hcost,?_⟩
  intro u i j
  rw [map_sum,map_sum]
  refine gridIdealClear.sum _ _ _ fun l hl => ?_
  rw [map_mul,map_mul]
  exact (finalJetSigned_integral (L:=L) (hfactor u l hl)).mul (clear ⟨u,⟨l,hl⟩⟩ i j)

#print axioms finalJetManyWeighted_ideal
end
end Q484.Signed.Direct
