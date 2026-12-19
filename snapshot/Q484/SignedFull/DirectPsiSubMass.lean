import Q484.SignedFull.DirectPsiTotal
import Q484.SignedFull.DirectPsiLayerMass

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Smooth MvPolynomial
variable {F I J V A : Type} [Field F] (φ : F →+* ℂ) {R : ℝ}

theorem psiInitialPoly_mass (a : A) :
    psiPolyMass φ (C (X a) : MvPolynomial V (MvPolynomial A F)) ≤ 1 := by
  refine (psiPolyMass_monomial φ 0 (X a)).trans ?_
  rw [map_X]
  exact simplexMass_X _

theorem psiInitial_mass (a : ChosenGenerator I J) (hR : 0 ≤ R) (h : ℕ) :
    psiLayerMass φ (psiInitial a) h ≤ R^h := by
  rw [psiLayerMass,psiInitial,PowerSeries.coeff_C]
  split
  · subst h
    rw [pow_zero]
    exact psiInitialPoly_mass φ a
  · simpa [psiPolyMass] using pow_nonneg hR h

theorem psiInitial_mul_mass (a : ChosenGenerator I J) (S : PsiSeries I J F) (h : ℕ) :
    psiLayerMass φ (psiInitial a * S) h ≤ psiLayerMass φ S h := by
  unfold psiInitial
  refine (psiLayerMass_C_mul φ _ S h).trans ?_
  exact mul_le_of_le_one_left (psiLayerMass_nonneg φ S h) (psiInitialPoly_mass φ a)

theorem psiSubstitution_mass (row col : J → I)
    (W : I → Fin 3 → PsiSeries I J F)
    (tor : J → Bool → PsiSeries I J F) (hR : 0 ≤ R)
    (hw : ∀ i r h, psiLayerMass φ (W i r) h ≤ R^h)
    (ht : ∀ j b h, psiLayerMass φ (tor j b) h ≤ R^h)
    (hi : ∀ j h, psiLayerMass φ (psiInverse (.inr (col j)) (W (row j) 1)) h ≤ R^h)
    (g : PsiGenerator I J) (h : ℕ) :
    psiLayerMass φ (psiSubstitution row col W tor g) h ≤ R^h := by
  rcases g with ((u | (⟨i|i,r⟩ | ⟨j,b⟩)) | j)
  · exact psiInitial_mass φ _ hR h
  · exact hw i r h
  · exact psiInitial_mass φ _ hR h
  · exact (psiInitial_mul_mass φ (.inr (.inr (j,b))) (tor j b) h).trans (ht j b h)
  · exact hi j h

#print axioms psiSubstitution_mass
end Q484.Signed.Direct
