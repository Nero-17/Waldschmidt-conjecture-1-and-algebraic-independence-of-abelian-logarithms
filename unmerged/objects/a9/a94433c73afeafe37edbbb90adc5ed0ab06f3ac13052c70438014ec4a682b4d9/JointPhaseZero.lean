import Q484.Local.DiscCollapseCoeff
import Q484.Local.DiscLetter
import Q484.Readout.GridInterface

namespace Q484.CrystalFull
open Q484.Local MvPolynomial Q484.Arch
variable {n l : ℕ} {F : Type} [Field F]

private theorem zero_collapse (P : MvPolynomial (Fin l ⊕ Fin n) F)
    (j : Fin l → ℕ) (A : ℕ) :
    (∑ a ∈ discIndices n A, P.coeff (discIndex j a) *
      ∏ u, (0 : F) ^ a u) =
    (discCollapse (0 : Fin n → F) P).coeff (Finsupp.equivFunOnFinite.symm j) := by
  classical
  have he (D : ℕ) : (∑ a ∈ discIndices n D, P.coeff (discIndex j a) *
      ∏ u, (0 : F) ^ a u) = P.coeff (discIndex j 0) := by
    rw [Finset.sum_eq_single (0 : Fin n → ℕ)]
    · simp
    · intro a _ ha
      obtain ⟨u,hu⟩ := Function.ne_iff.mp ha
      rw [Finset.prod_eq_zero (Finset.mem_univ u) (zero_pow (show a u ≠ 0 from hu)), mul_zero]
    · simp [mem_discIndices]
  rw [discCollapse_coeff, he]
  exact (he _).symm

private theorem zero_mono (k : Fin l → ℕ) :
    (∏ i, (X i : MvPolynomial (Fin l) F) ^ k i) =
      monomial (Finsupp.equivFunOnFinite.symm k) 1 := by
  have hid : aeval (R := F) (X : Fin l → MvPolynomial (Fin l) F) =
      AlgHom.id F (MvPolynomial (Fin l) F) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X, AlgHom.id_apply]
  have he := aeval_monomial (X : Fin l → MvPolynomial (Fin l) F)
    (Finsupp.equivFunOnFinite.symm k) (1 : F)
  rw [hid, AlgHom.id_apply, Finsupp.prod_fintype _ _ (by simp)] at he
  change monomial (Finsupp.equivFunOnFinite.symm k) (1 : F) =
    C 1 * ∏ i, X i ^ k i at he
  rw [show (C (1 : F) : MvPolynomial (Fin l) F) = 1 from map_one C,one_mul] at he
  exact he.symm

theorem joint_disc_zero (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (x : F) (A J : ℕ) (P : (Fin l → ℕ) → F) (j : Fin l → ℕ)
    (hj : (∑ u, j u) ≤ A + J) :
    eval (discParameter (0 : Fin n → F)) (discJet h x A J P j) = P j := by
  classical
  have hz (i : Fin l) : discOffset h x 0 i = 0 := by
    unfold discOffset
    split <;> simp
  rw [discJet_eval]
  simp only [← Finset.mul_sum, Pi.zero_apply, zero_collapse, discCollapse_prod, hz,
    map_zero, add_zero, zero_mono, coeff_monomial, EmbeddingLike.apply_eq_iff_eq]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk, Ne.symm hk]
  · simp [mem_discIndices,hj]

end Q484.CrystalFull


