import Q484.CrystalFull.JetFrameNorm

namespace Q484.Signed.Direct
open Q484.CrystalFull MvPolynomial
variable {V X J F K : Type*} [Field F] [NormedField K]

theorem jetGaussNorm_monomial (φ : F →+* K) (d : X →₀ ℕ) (a : F) :
    jetGaussNorm φ (monomial d a) = ‖φ a‖ := by
  classical
  apply le_antisymm
  · unfold jetGaussNorm
    apply Finset.sup'_le
    intro i _
    rw [coeff_monomial]
    split
    · exact le_rfl
    · rw [map_zero,norm_zero]
      exact norm_nonneg _
  · simpa using jetGaussNorm_coeff φ (monomial d a) d

theorem finalJetPsiGauss [Fintype X] (φ : F →+* K)
    (P : MvPolynomial (V ⊕ X ⊕ Unit ⊕ (J × Bool)) F)
    (m : (V ⊕ X ⊕ Unit ⊕ (J × Bool)) →₀ ℕ) :
    jetGaussNorm φ (monomial (Finsupp.equivFunOnFinite.symm
      (fun x : X => m (.inr (.inl x)))) (P.coeff m)) ≤ jetGaussNorm φ P := by
  rw [jetGaussNorm_monomial]
  exact jetGaussNorm_coeff φ P m

#print axioms finalJetPsiGauss
end Q484.Signed.Direct
