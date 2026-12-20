import Q484.HeightComplex.FactorPower

namespace Q484.Height.ComplexFactor
open MvPolynomial Q484.Smooth
noncomputable section

theorem factor_character_poly {V I : Type*} [Fintype I]
    {K : I → Type*} [∀ i, Fintype (K i)]
    (a : ℂ) (A B z t ζ : I → ℂ) (h : ∀ i, K i → ℤ) (q F γ : ∀ i, K i → ℂ)
    (hne : ∀ i j, F i j ≠ 0) (u v : ∀ i, K i → V) (x : V → ℂ)
    (hu : ∀ i j, x (u i j) = torusY (F i) (q i) (γ i) (t i) j)
    (hv : ∀ i j, x (v i j) = (x (u i j))⁻¹) :
    (∏ i, torusPoly (u i) (v i) (h i)).totalDegree ≤ (∑ i, ∑ j, (h i j).natAbs) ∧
    simplexMass (∏ i, torusPoly (u i) (v i) (h i)) ≤ 1 ∧
    Complex.exp (a + ∑ i, (A i * z i + B i * t i + ∑ j, (h i j : ℂ) * γ i j)) =
      Complex.exp a * eval x (∏ i, torusPoly (u i) (v i) (h i)) *
        ∏ i, (Complex.exp (adjustedB (B i) (h i) (q i) * (t i - ζ i)) *
          elliptic (A i) (B i) (h i) (q i) (F i) (z i) (ζ i)) := by
  refine ⟨(totalDegree_finsetProd _ _).trans
    (Finset.sum_le_sum fun i _ => torusPoly_degree (u i) (v i) (h i)), ?_, ?_⟩
  · exact (simplexMass_prod _ _).trans (Finset.prod_le_one₀
      (fun _ _ => simplexMass_nonneg _) (fun i _ => torusPoly_mass (u i) (v i) (h i)))
  · have e (i : I) : eval x (torusPoly (u i) (v i) (h i)) =
        ∏ j, torusY (F i) (q i) (γ i) (t i) j ^ h i j := by
      rw [torusPoly_eval _ _ _ _ (hv i)]
      simp only [hu]
    rw [factor_character a A B z t ζ h q F γ hne, map_prod]
    simp only [e]

end
end Q484.Height.ComplexFactor

