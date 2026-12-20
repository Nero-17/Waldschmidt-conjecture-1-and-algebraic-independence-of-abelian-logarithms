import Q484.MixedFull.TorusJetPolynomial
import Q484.HeightFull.ChosenIdealWord
import Q484.Readout.JetClears

namespace Q484.Signed.Direct
open Q484.Mixed Q484.HeightGrid Q484.Readout Q484.Smooth NumberField MvPolynomial
variable {F V I T : Type} [Field F] [NumberField F] [Fintype I] [Fintype T] {d : ℕ}

theorem torusIntMul {D : Ideal (𝓞 F)} {P : MvPolynomial V F} (a : ℤ)
    (hp : gridIdealClear D P) : gridIdealClear D (C (a : F) * P) := by
  have ha : IdealClears (⊤ : Ideal (𝓞 F)) (a : F) := fun z _ => ⟨z*a, by simp⟩
  simpa using (gridIdealClear.of_scalar ha).mul hp

private theorem invClear (n : ℕ) (hn : n ≠ 0) :
    IdealClears (Ideal.span {(n : 𝓞 F)}) ((n : F)⁻¹) := by
  intro a ha
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ha
  refine ⟨b,?_⟩
  rw [map_mul,map_natCast,mul_comm (n : F),mul_assoc,mul_inv_cancel₀ (by exact_mod_cast hn),mul_one]

theorem torusRootsClear {N : ℕ} (hN : N ≠ 0) (ζ : T → Fˣ)
    (hζ : ∀ i, (ζ i : F)^N = 1) (a : T → ℤ) :
    IdealClears (⊤ : Ideal (𝓞 F)) (∏ i, (ζ i : F)^a i) := by
  have hz : (∏ i, (ζ i : F)^a i)^N = 1 := by
    rw [← Finset.prod_pow]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,hζ,one_zpow]
  have hi : IsIntegral ℤ (∏ i, (ζ i : F)^a i) :=
    ⟨Polynomial.X^N-Polynomial.C (1:ℤ), Polynomial.monic_X_pow_sub_C (1:ℤ) hN, by simp [hz]⟩
  intro z _
  let c : 𝓞 F := ⟨_,hi⟩
  refine ⟨z * c,?_⟩
  rw [map_mul]
  rfl

theorem torusWeightProduct_ideal (W : Fin d → MvPolynomial V F) (k : Fin d → ℕ)
    {D : Ideal (𝓞 F)} {J : ℕ} (hw : ∀ i, gridIdealClear D (W i)) (hk : ∑ i, k i ≤ J) :
    gridIdealClear (D ^ J * factorialIdeal J)
      (∏ i, W i ^ k i * C (((k i).factorial : F)⁻¹)) := by
  have prod (s : Finset (Fin d)) :
      gridIdealClear (D ^ (∑ i ∈ s, k i) * factorialIdeal (∑ i ∈ s, k i))
        (∏ i ∈ s, W i ^ k i * C (((k i).factorial : F)⁻¹)) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty]; exact gridIdealClear.one _
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi,pow_add]
      refine ((((hw i).pow _).mul (gridIdealClear.of_scalar
        (invClear _ (Nat.factorial_ne_zero (k i))))).mul ih).restrict ?_
      apply le_trans (Ideal.mul_mono le_rfl (factorialIdeal_add_le _ _))
      unfold factorialIdeal
      exact le_of_eq (by ac_rfl)
  exact (prod Finset.univ).restrict (Ideal.mul_mono (Ideal.pow_le_pow_right hk) (factorialIdeal_anti hk))


private theorem torusCharacterClear (j N : ℕ) (hN : N ≠ 0) (ζ : T → Fˣ)
    (hζ : ∀ i, (ζ i : F)^N = 1) (a : T → ℤ) (cut : ℕ) :
    gridIdealClear (Ideal.span {(N : 𝓞 F)} ^ cut * factorialIdeal cut)
      (jetCut (characterLayer I j N ζ a) cut) := by
  have root := torusRootsClear hN ζ hζ a
  have lin (u : I ⊕ T → ℤ) : gridIdealClear (⊤ : Ideal (𝓞 F))
      (∑ i, C (u i : F) * X i) := by
    refine gridIdealClear.sum _ _ _ fun i _ => torusIntMul _ ?_
    intro m z _
    refine ⟨z * (X i : MvPolynomial (I ⊕ T) (𝓞 F)).coeff m, ?_⟩
    rw [map_mul, ← coeff_map, map_X]
  have sc : IdealClears (Ideal.span {(N : 𝓞 F)}) ((j : F) / N) := by
    have hj : IdealClears (⊤ : Ideal (𝓞 F)) (j : F) := fun z _ => ⟨z*j,by simp⟩
    simpa [div_eq_mul_inv] using hj.mul (invClear N hN)
  refine gridIdealClear.sum _ _ _ fun h hh => ?_
  have le := Nat.le_of_lt_succ (Finset.mem_range.mp hh)
  have base := (gridIdealClear.of_scalar sc).mul (lin (Sum.elim (fun _ => 0) a))
  simp only [Ideal.mul_top] at base
  have layer := (base.pow h).mul (gridIdealClear.of_scalar (invClear _ (Nat.factorial_ne_zero h)))
  have full := (gridIdealClear.of_scalar root).mul layer
  simp only [Ideal.top_mul] at full
  exact full.restrict (Ideal.mul_mono (Ideal.pow_le_pow_right le) (factorialIdeal_anti le))

theorem torusJetPolynomial_ideal (j N : ℕ) (hN : N ≠ 0) (ζ : T → Fˣ)
    (hζ : ∀ i, (ζ i : F)^N = 1) (a : T → ℤ)
    (W : Fin d → MvPolynomial (I ⊕ T) F) (k : Fin d → ℕ) (cut : ℕ)
    {D : Ideal (𝓞 F)} {J : ℕ} (hw : ∀ i, gridIdealClear D (W i)) (hk : ∑ i, k i ≤ J) :
    gridIdealClear ((Ideal.span {(N : 𝓞 F)} ^ cut * factorialIdeal cut) *
      (D ^ J * factorialIdeal J)) (torusJetPolynomial I j N ζ a W k cut) := by
  refine (torusCharacterClear (I:=I) j N hN ζ hζ a cut).mul ?_
  exact torusWeightProduct_ideal W k hw hk

#print axioms torusJetPolynomial_ideal
end Q484.Signed.Direct
