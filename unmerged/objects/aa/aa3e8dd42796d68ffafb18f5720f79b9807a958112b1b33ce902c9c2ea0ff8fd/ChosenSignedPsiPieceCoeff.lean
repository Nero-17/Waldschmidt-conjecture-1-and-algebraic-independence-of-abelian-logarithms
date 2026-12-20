import Q484.SignedFull.DirectPsiCutEval
import Q484.SignedFull.DirectFinalJetFieldMass

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal Q484.Smooth MvPolynomial

variable {I J F : Type} [Field F] [CharZero F] [Fintype I] [Fintype J] {h : ℕ}

theorem directPsiPiece_coeff (σ : F →ₐ[ℚ] ℂ) (scale : I → F) (idx : Fin h → MarkParam I J)
    (q : MvPolynomial (ChosenGenerator I J) F) (m : ChosenGenerator I J →₀ ℕ)
    {M : ℝ} (hs : ∀ i, ‖σ (scale i)‖ ≤ M) (l : (MarkIndex I J ⊕ PsiMoving I J) →₀ ℕ) :
    ‖σ ((directPsiPiece scale idx q m).coeff l)‖ ≤ (max 1 M)^h * ‖σ (q.coeff m)‖ := by
  classical
  have hcoeff := simplexMass_partial (MvPolynomial.map σ.toRingHom (directPsiPiece scale idx q m)) {l}
  rw [Finset.sum_singleton,coeff_map] at hcoeff
  refine hcoeff.trans ?_
  rw [← gridNodeSimplex, directPsiPiece]
  refine (gridNodeMul σ _ _).trans ?_
  rw [jetNodeRename σ _ Sum.inl_injective,jetNodeRename σ _ Sum.inr_injective]
  refine mul_le_mul ?_ ?_ (nodeMass_pos₀ _ _ _) (by positivity)
  · rw [gridNodeSimplex,directPsiFactor,map_prod]
    have hv (a : MarkParam I J) :
        simplexMass (MvPolynomial.map σ.toRingHom
          (Sum.elim X (C ∘ scale) a : MvPolynomial (MarkIndex I J) F)) ≤ max 1 M := by
      cases a with
      | inl j =>
        simp only [Sum.elim_inl,map_X]
        exact (simplexMass_X _).trans (le_max_left _ _)
      | inr i =>
        simp only [Sum.elim_inr, Function.comp_apply, map_C]
        exact (simplexMass_C _).trans ((hs i).trans (le_max_right _ _))
    refine (simplexMass_prod _ _).trans ((Finset.prod_le_prod₀
      (fun _ _ => simplexMass_nonneg _) (fun j _ => hv (idx j))).trans ?_)
    simp
  · rw [gridNodeSimplex,psiMovingPoly,map_monomial]
    exact simplexMass_monomial _ _

#print axioms directPsiPiece_coeff
end Q484.Signed.Direct
