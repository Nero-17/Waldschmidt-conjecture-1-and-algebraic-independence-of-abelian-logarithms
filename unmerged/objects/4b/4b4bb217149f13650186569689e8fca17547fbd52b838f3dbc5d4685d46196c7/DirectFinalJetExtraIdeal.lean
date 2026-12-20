import Q484.SignedFull.DirectFinalJetTorusIdeal
import Q484.SignedFull.DirectFinalJetExtra
import Q484.SignedFull.DirectFinalJetConvIdeal

namespace Q484.Signed.Direct
open Q484.Crystal Q484.Mixed Q484.HeightGrid Q484.Readout Q484.Smooth NumberField MvPolynomial
variable {I J S F V : Type} [Field F] [NumberField F] {n : ℕ} {D E : Ideal (𝓞 F)}

theorem finalScalarPolynomial_integral (e : Fin n ≃ Col I J) (x : 𝓞 F) (r : ℕ)
    (k : Fin n →₀ ℕ) :
    gridIdealClear ⊤ (finalScalarPolynomial V e (algebraMap (𝓞 F) F x) r k) := by
  let φ := algebraMap (𝓞 F) F
  let P : MvPowerSeries (Fin n) (𝓞 F) := (MvPowerSeries.C x + MvPowerSeries.X (e.symm .scalar)) ^ r
  have h : MvPowerSeries.map φ P = finalScalarSeries e (φ x) r := by
    simp [P,finalScalarSeries]
  apply gridIdealClear.of_scalar
  intro b _
  refine ⟨b * MvPowerSeries.coeff k P,?_⟩
  change φ b * MvPowerSeries.coeff k (finalScalarSeries e (φ x) r) = φ _
  rw [← h, MvPowerSeries.coeff_map,map_mul]

theorem finalJetExtra_ideal (e : Fin n ≃ Col I J) (x : 𝓞 F) (r : ℕ)
    (tor : (Fin n → ℕ) → MvPolynomial V F) (k : Fin n → ℕ)
    (ht : ∀ j ≤ k, gridIdealClear D (tor j)) :
    gridIdealClear D (finalJetExtra e (algebraMap (𝓞 F) F x) r tor k) := by
  unfold finalJetExtra
  rw [← Ideal.top_mul D]
  exact jetConvolution_ideal (fun j _ => finalScalarPolynomial_integral e x r _) ht

variable [Fintype J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (curve : I → S) (u₀ : S) (n₀ : ℕ) (row col : J → I)
    (χ q₀ : I → MvPolynomial (FinalParam I J S) F)
    (e : Fin n ≃ Col I J) (a : J → ℤ)
    (hχ : ∀ i, gridIdealClear D (χ i)) (hq : ∀ i, gridIdealClear D (q₀ i))

include hχ hq
theorem finalJetTorusWeight_clear (i : Fin n) :
    gridIdealClear D (finalJetTorusWeight curve u₀ n₀ row col χ q₀ e a i) := by
  have sub {P Q : MvPolynomial (FinalParam I J S) F} (hp : gridIdealClear D P)
      (hq' : gridIdealClear D Q) : gridIdealClear D (P-Q) := by
    simpa [sub_eq_add_neg] using hp.add (torusIntMul (-1) hq')
  have single (j : Col I J) : gridIdealClear ⊤ ((Pi.single (e i) 1 :
      Col I J → MvPolynomial (FinalParam I J S) F) j) := by
    by_cases he : j = e i
    · rw [he,Pi.single_eq_same]; exact gridIdealClear.one _
    · rw [Pi.single_eq_of_ne he]; exact gridIdealClear.zero _
  refine gridIdealClear.sum _ _ _ fun t _ => torusIntMul _ ?_
  simp only [finalJetMatrix,Matrix.of_apply,transportedJet]
  refine sub ((sub ((single _).restrict le_top) ?_).add ?_) ?_
  · simpa using (hχ (col t)).mul (single (.log (row t) 0))
  · simpa using (hq (col t)).mul (single (.log (row t) 1))
  · have hn : gridIdealClear ⊤ (n₀ : MvPolynomial (FinalParam I J S) F) := by
      rw [← map_natCast (C : F →+* MvPolynomial (FinalParam I J S) F)]
      exact gridIdealClear.of_scalar (fun z _ => ⟨z*n₀, by simp⟩)
    have hx : gridIdealClear ⊤ (X (.inl (.inr t)) : MvPolynomial (FinalParam I J S) F) := by
      intro m z _
      refine ⟨z * (X (.inl (.inr t)) : MvPolynomial (FinalParam I J S) (𝓞 F)).coeff m, ?_⟩
      rw [map_mul, ← coeff_map, map_X]
    exact (((hn.mul (single .scalar)).mul hx)).restrict (by simp)

theorem finalJetExtra_torus_clear (x : 𝓞 F) (r : ℕ) (ρ : J → Fˣ) (k : Fin n → ℕ)
    {M : ℕ} (hρ : IdealClears E (∏ t, (ρ t : F)^a t)) (hk : ∑ i, k i ≤ M) :
    gridIdealClear (E * (D ^ M * factorialIdeal M))
      (finalJetExtra e (algebraMap (𝓞 F) F x) r
        (finalJetTorusPolynomial curve u₀ n₀ row col χ q₀ e a ρ) k) := by
  refine finalJetExtra_ideal e x r _ k fun j hj => ?_
  exact (gridIdealClear.of_scalar hρ).mul (torusWeightProduct_ideal _ j
    (finalJetTorusWeight_clear curve u₀ n₀ row col χ q₀ e a hχ hq)
    ((Finset.sum_le_sum fun i _ => hj i).trans hk))

#print axioms finalJetExtra_torus_clear
end Q484.Signed.Direct
