import Q484.HeightGrid.ArchMass
import Q484.SignedFull.DirectFinalJetPsiEval

namespace Q484.HeightGrid
open Q484.Signed.Direct MvPolynomial

variable {V X U F : Type} [Fintype V] [Fintype X] [Fintype U] [Field F]

theorem chosen_signed_psi_weight_bound
    {Ψ : MvPolynomial (V ⊕ X ⊕ Unit ⊕ (U × Bool)) F}
    {D : ℕ} (hD : Ψ.totalDegree ≤ D) {l} (hl : l ∈ Ψ.support) :
    finalJetPsiScalar l + (∑ j, |(finalJetPsiWeight l j : ℝ)|) ≤ (D:ℝ) := by
  classical
  have ht : (∑ i, l i) ≤ D := by
    have hs : (∑ i ∈ l.support, l i) = ∑ i, l i := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      exact not_not.mp (mt Finsupp.mem_support_iff.mpr hi)
    rw [← hs]
    exact (le_totalDegree hl).trans hD
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type] at ht
  simp only [Fintype.sum_unique, Fintype.sum_bool] at ht
  have h : finalJetPsiScalar l + (∑ j : U, (l (.inr (.inr (.inr (j,true)))) +
      l (.inr (.inr (.inr (j,false)))))) ≤ D := by
    unfold finalJetPsiScalar
    exact le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_add_left _ _) ht)
  refine le_trans (add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_))
    (show (finalJetPsiScalar l : ℝ) + (∑ j : U, ((l (.inr (.inr (.inr (j,true)))) : ℝ) +
      l (.inr (.inr (.inr (j,false)))))) ≤ (D:ℝ) by exact_mod_cast h)
  unfold finalJetPsiWeight
  push_cast
  exact (abs_sub _ _).trans (by simp)

theorem chosen_signed_psi_global (n n₀ J L : ℕ) {M : ℝ} (hM : 0 ≤ M)
    {Ψ : MvPolynomial (V ⊕ X ⊕ Unit ⊕ (U × Bool)) F}
    {D : ℕ} (hD : Ψ.totalDegree ≤ D) :
    globalMass Ψ.support (fun l => ((J:ℝ)+1)^n * (1+(1:ℝ))^(finalJetPsiScalar l) *
      (1 * max 1 ((∑ j, |(finalJetPsiWeight l j : ℝ)|)*(2*(1+(n₀:ℝ)+M)))^J) * (L:ℝ)^J) ≤
    ((J:ℝ)+1)^n * (2:ℝ)^D * (1 * max 1 ((D:ℝ)*(2*(1+(n₀:ℝ)+M)))^J) * (L:ℝ)^J := by
  classical
  unfold globalMass
  apply Finset.max'_le
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl | hy
  · positivity
  obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hy
  have he := chosen_signed_psi_weight_bound hD hl
  have hs : finalJetPsiScalar l ≤ D := by
    exact_mod_cast (le_trans (le_add_of_nonneg_right
      (Finset.sum_nonneg fun j _ => abs_nonneg (finalJetPsiWeight l j : ℝ))) he)
  have hw := le_trans (le_add_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) (finalJetPsiScalar l))) he
  rw [show (1:ℝ)+1 = 2 by norm_num]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hs)
    (by positivity)) ?_ (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (max_le_max le_rfl (mul_le_mul_of_nonneg_right hw (by positivity))) _) (by positivity)

#print axioms chosen_signed_psi_global
end Q484.HeightGrid

