import Q484.SignedFull.DirectPsiInverse

namespace Q484.Signed.Direct
open PowerSeries
noncomputable section
variable {V W F : Type} [Field F] [CharZero F]
variable (P : PowerSeries (MvPolynomial V (MvPolynomial W F)))
set_option maxHeartbeats 1200000

def psiExp : PowerSeries (MvPolynomial V (MvPolynomial W F)) :=
  PowerSeries.subst P (PowerSeries.exp F)

theorem psiExp_coeff (h0 : constantCoeff P = 0) (n : ℕ) :
    coeff n (psiExp P) = ∑ k ∈ Finset.range (n+1),
      MvPolynomial.C (MvPolynomial.C ((k.factorial : F)⁻¹)) * coeff n (P^k) := by
  rw [psiExp, coeff_subst' (HasSubst.of_constantCoeff_zero' h0)]
  have he (k : ℕ) : coeff k (PowerSeries.exp F) • coeff n (P^k) =
      MvPolynomial.C (MvPolynomial.C ((k.factorial : F)⁻¹)) * coeff n (P^k) := by
    rw [coeff_exp, map_div₀, map_one, map_natCast, one_div, Algebra.smul_def]
    rfl
  simp only [he]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  change k ∈ Finset.range (n+1)
  rw [Finset.mem_range]
  by_contra! h
  obtain ⟨u,hu⟩ := X_dvd_iff.mpr h0
  apply hk
  simp [hu, mul_pow, coeff_X_pow_mul', show ¬ k ≤ n by omega]

theorem psiExp_homogeneous (h0 : constantCoeff P = 0)
    (h : ∀ n, (coeff n P).IsHomogeneous n) (n : ℕ) :
    (coeff n (psiExp P)).IsHomogeneous n := by
  rw [psiExp_coeff P h0]
  apply MvPolynomial.IsHomogeneous.sum
  intro k _
  simpa only [zero_add] using
    (MvPolynomial.isHomogeneous_C V (MvPolynomial.C ((k.factorial : F)⁻¹) : MvPolynomial W F)).mul
      (psiInverse_pow_homogeneous P h k n)

theorem psiExp_neg_homogeneous (h0 : constantCoeff P = 0)
    (h : ∀ n, (coeff n P).IsHomogeneous n) (n : ℕ) :
    (coeff n (psiExp (-P))).IsHomogeneous n := by
  apply psiExp_homogeneous _ (by simp [h0]) _ n
  exact fun j => by rw [map_neg]; exact (h j).neg

theorem psiExp_mul_neg (h0 : constantCoeff P = 0) :
    psiExp P * psiExp (-P) = 1 := by
  have hp := HasSubst.of_constantCoeff_zero' h0
  have hx : HasSubst (-(X : PowerSeries F)) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  have he : subst P (evalNegHom (PowerSeries.exp F)) = psiExp (-P) := by
    rw [evalNegHom, rescale_eq_subst, neg_one_smul, subst_comp_subst_apply hx hp]
    have ht : subst P (-(X : PowerSeries F)) = -P := by
      rw [← coe_substAlgHom hp, map_neg, coe_substAlgHom hp, subst_X hp]
    rw [ht, psiExp]
  rw [← he, psiExp, ← subst_mul hp, exp_mul_exp_neg_eq_one, ← coe_substAlgHom hp, map_one]

#print axioms psiExp_mul_neg
#print axioms psiExp_homogeneous
end
end Q484.Signed.Direct
