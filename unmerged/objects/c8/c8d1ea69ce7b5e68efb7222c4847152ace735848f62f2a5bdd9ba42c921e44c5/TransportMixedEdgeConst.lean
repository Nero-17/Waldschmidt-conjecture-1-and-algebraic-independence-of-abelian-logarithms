import Q484.CrystalFull.TransportAugmentedRead
namespace Q484.CrystalFull
open Q484.Crystal Polynomial
universe u
variable {U D : Type u} [CommRing U] [CommRing D] [Algebra U D]
    {N : ℕ} {I : Ideal U} {d : DividedPowers I}

theorem transportMixedEdgeConst (repr : D →ₗ[U] (ℕ →₀ U))
    (φ : AdjoinRoot (X^N : U[X]) →ₐ[U] D)
    (ev : ∀ x : U, x ∈ I → D →ₐ[U] U)
    (hev : ∀ x hx, ev x hx (φ (AdjoinRoot.root _)) = x)
    (eval_repr : ∀ x hx z, pdEvaluate d x (repr z) = ev x hx z)
    (F : U[X]) : repr (φ (AdjoinRoot.mk (X^N : U[X]) F)) 0 = F.coeff 0 := by
  have hz (f : ℕ →₀ U) : pdEvaluate d 0 f = f 0 := by
    rw [pdEvaluate, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_eq_single 0]
    · rw [d.dpow_zero I.zero_mem, smul_eq_mul, mul_one]
    · intro n _ hn
      have h : d.dpow n (0 * 0) = (0 : U)^n * d.dpow n 0 := d.dpow_mul I.zero_mem
      rw [zero_mul, zero_pow hn, zero_mul] at h
      rw [h, smul_zero]
    · intro h
      rw [Finsupp.notMem_support_iff.mp h, zero_smul]
  rw [← hz, eval_repr 0 I.zero_mem, coeff_zero_eq_eval_zero]
  induction F using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, eval_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, map_mul, map_pow,
      eval_mul, eval_pow, eval_X, eval_C]
    change (ev 0 I.zero_mem) (φ (algebraMap U _ a)) *
      (ev 0 I.zero_mem (φ (AdjoinRoot.root _))) ^ n = _
    rw [φ.commutes, (ev 0 I.zero_mem).commutes, hev]
    rfl

#print axioms transportMixedEdgeConst
end Q484.CrystalFull
