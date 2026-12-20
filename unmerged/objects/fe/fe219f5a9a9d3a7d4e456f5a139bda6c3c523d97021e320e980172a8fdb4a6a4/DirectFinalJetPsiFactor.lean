import Q484.CrystalFull.JetGaussEval

namespace Q484.Signed.Direct
open MvPolynomial
variable {V W F K : Type*} [Field F] [NormedField K]

theorem finalJetPsiMonomial_bound (φ : F →+* K) (z : V → K) (d : V →₀ ℕ)
    {A : ℕ} (hd : (∑ v ∈ d.support, d v) ≤ A)
    {bound : ℝ} (hz : ∀ v, ‖z v‖ ≤ bound) :
    ‖eval₂Hom φ z (monomial d (1:F))‖ ≤ (max 1 bound)^A := by
  classical
  rw [eval₂Hom_monomial,map_one,one_mul]
  change ‖∏ v ∈ d.support, z v ^ d v‖ ≤ _
  rw [norm_prod]
  refine le_trans ?_ (pow_le_pow_right₀ (le_max_left 1 bound) hd)
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((hz v).trans (le_max_right _ _)) _

theorem finalJetPsiFactor_bound [Fintype V] (φ : F →+* K) (z : V → K)
    {P : MvPolynomial (V ⊕ W) F} {m : (V ⊕ W) →₀ ℕ} (hm : m ∈ P.support)
    {A : ℕ} (hA : P.totalDegree ≤ A) {bound : ℝ} (hz : ∀ v, ‖z v‖ ≤ bound) :
    ‖eval₂Hom φ z (monomial (Finsupp.equivFunOnFinite.symm (fun v : V => m (.inl v))) (1:F))‖ ≤
      (max 1 bound)^A := by
  classical
  let d := Finsupp.equivFunOnFinite.symm (fun v : V => m (.inl v))
  have he (v : V) : d v = m (.inl v) :=
    congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun v : V => m (.inl v))) v
  have hsub : d.support.image (Sum.inl : V → V ⊕ W) ⊆ m.support := by
    intro j hj
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hj
    rw [Finsupp.mem_support_iff,← he]
    exact Finsupp.mem_support_iff.mp hv
  refine finalJetPsiMonomial_bound φ z d ?_ hz
  refine le_trans ?_ ((le_totalDegree hm).trans hA)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset hsub (f := fun j => m j))
  rw [Finset.sum_image (Sum.inl_injective.injOn)]
  exact le_of_eq (Finset.sum_congr rfl fun v _ => he v)

#print axioms finalJetPsiFactor_bound
end Q484.Signed.Direct

