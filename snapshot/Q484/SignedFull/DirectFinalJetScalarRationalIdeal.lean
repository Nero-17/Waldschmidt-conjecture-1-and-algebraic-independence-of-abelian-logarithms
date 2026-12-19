import Q484.SignedFull.DirectFinalJetManyIdeal
import Q484.Smooth.Principal
namespace Q484.Signed.Direct
open Q484.Crystal Q484.Mixed Q484.Local Q484.Readout Q484.PositiveSection NumberField
open Q484.HeightGrid Q484.Smooth Q484.JointCrystal Q484.Arch Q484.Tensor
noncomputable section
set_option maxHeartbeats 700000
variable {Y U Λ F : Type} [Field F] [NumberField F] [DecidableEq Y]

theorem finalScalarPolynomial_rational {I J V : Type} {n N r M : ℕ}
    (e : Fin n ≃ Col I J) (x : F) (hx : (N:F)*x ∈ (integralClosure ℤ F).toSubring)
    (hr : r ≤ M) (k : Fin n →₀ ℕ) :
    gridIdealClear (Ideal.span {((N^M : ℕ) : 𝓞 F)}) (finalScalarPolynomial V e x r k) := by
  let φ := algebraMap (𝓞 F) F
  let a : 𝓞 F := ⟨(N:F)*x,hx⟩
  let P : MvPowerSeries (Fin n) (𝓞 F) := (MvPowerSeries.C a +
    MvPowerSeries.C (N : 𝓞 F) * MvPowerSeries.X (e.symm .scalar)) ^ r
  have h : MvPowerSeries.map φ P = MvPowerSeries.C ((N:F)^r) * finalScalarSeries e x r := by
    have ha : φ a = (N:F)*x := rfl
    simp only [P, map_pow, map_add, map_mul, MvPowerSeries.map_C, MvPowerSeries.map_X,
      ha,map_natCast,finalScalarSeries,← mul_pow, mul_add]
  apply gridIdealClear.of_scalar
  apply idealClears_natCast
  have hint : (N:F)^r * MvPowerSeries.coeff k (finalScalarSeries e x r) ∈
      (integralClosure ℤ F).toSubring := by
    rw [← MvPowerSeries.coeff_C_mul, ← h, MvPowerSeries.coeff_map]
    exact (MvPowerSeries.coeff k P).property
  rw [Nat.cast_pow,← Nat.sub_add_cancel hr,pow_add,mul_assoc]
  exact Subring.mul_mem _ (Subring.pow_mem _ ((integralClosure ℤ F).natCast_mem N) _) hint

theorem finalScalarPrice (N M : ℕ) :
    normalizedLogNorm (Ideal.span {((N^M : ℕ) : 𝓞 F)}) = (M : ℝ) * Real.log N := by
  rw [normalizedLogNorm_natCast,Nat.cast_pow,Real.log_pow]

open MvPolynomial
variable {ι I J₀ C₀ : Type} [Fintype (Col I J₀)] [DecidableEq (Col I J₀)] {n : ℕ}
    [Fintype ι] [Fintype I] [Fintype J₀] [Fintype C₀]
    (curve : I → C₀) (u₀ : C₀) (n₀ : ℕ) (row col : J₀ → I)
    (χ q₀ : I → MvPolynomial (FinalParam I J₀ C₀) F)
    (label : ι → I ⊕ Fin 2) (e : Fin n ≃ Col I J₀) (c : ι → F)
    (z : Y → ι × Fin 3 → F) (s : U → Finset Λ) (f : U → Λ → MvPolynomial (ι × Fin 3) F)


theorem finalJetManyWeighted_rational_ideal (L J : ℕ) {d : ℕ} {H G R : ℝ}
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
    (hpower : ∀ u, ∀ l ∈ s u, power u l ≤ M) :
    ∃ B : Ideal (𝓞 F), B ≠ ⊥ ∧
      normalizedLogNorm B ≤ finalJetPrice (FinalParam I J₀ C₀) ι n J d H G R ∧
      ∀ u i j, gridIdealClear (A * (B * (Ideal.span {((N^M : ℕ) : 𝓞 F)} * (E * (D ^ J * factorialIdeal J)))))
        (rename signedSlot (finalJetTranslate L (∑ l ∈ s u, factor u l * productJet J (fun y =>
          jetConvolution (fun m => finalJetPolynomial curve u₀ n₀ row col χ q₀ label e c (z y) (f u l) m)
            (finalJetExtra e (scalar u y) (power u l)
              (finalJetTorusPolynomial curve u₀ n₀ row col χ q₀ e (expo u l) (tor u y)))) i j))) := by
  let T := (u : U) × ↥(s u)
  obtain ⟨B,hB,hcost,clear⟩ := (finalJetPolynomial_height curve u₀ n₀ row col χ q₀ label e c z
    (fun t : T => f t.1 t.2.val) (J:=J) (fun t => hd t.1 t.2.val t.2.property) hχ hq
    (hf.mono (by rintro _ ⟨t,m,rfl⟩; exact ⟨t.1,t.2.val,t.2.property,m,rfl⟩) le_rfl)
    hw hz).ideal
  refine ⟨B,hB,hcost,fun u i j => finalJetSigned_integral ?_⟩
  refine gridIdealClear.sum _ _ _ fun l hl => (hfactor u l hl).mul (productJet_clear _ ?_ i j)
  intro y k hk
  refine jetConvolution_ideal ?_ ?_
  · intro b hb m
    have h : (∑ t, b t) ≤ J := (Finset.sum_le_sum fun t _ => hb t).trans hk
    exact clear _ ⟨y,⟨u,⟨l,hl⟩⟩,⟨b,(mem_discIndices _ _ _).mpr h⟩,m,rfl⟩
  · intro b hb
    unfold finalJetExtra
    refine jetConvolution_ideal (fun a _ => finalScalarPolynomial_rational e _ (hscalar u y)
      (hpower u l hl) _) ?_
    intro a ha
    exact (gridIdealClear.of_scalar (htor u l hl y)).mul (torusWeightProduct_ideal _ a
      (finalJetTorusWeight_clear curve u₀ n₀ row col χ q₀ e (expo u l) hχD hqD)
      ((Finset.sum_le_sum fun t _ => (ha t).trans (hb t)).trans hk))

#print axioms finalJetManyWeighted_rational_ideal
end
end Q484.Signed.Direct

