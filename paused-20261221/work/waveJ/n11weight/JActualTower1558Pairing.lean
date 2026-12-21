import JActualTower1549Tangent
namespace Q484.Curve
universe u
theorem tower1558Pairing {ι F : Type*} {K L : Type u}
    [Fintype ι] [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    [IsAlgClosed F] [CharZero K]
    (r a : ι → ℕ)
    (e : ∀ j, (Fin (r j) ⊕ Fin (a j - r j)) ≃ Fin (a j))
    (M : ∀ j, Matrix (Fin (r j)) (Fin (a j)) L)
    (h : AlgebraicIndependent F (fun s : Σ j, Fin (r j) × Fin (a j) =>
      M s.1 s.2.1 s.2.2))
    (hk : Algebra.trdeg F K ≤ 1)
    (D : Derivation F K K) (t : K) (ht : D t = 1)
    (deficient : ∃ i, r i < a i)
    (pull : ∀ i, (Fin (a i) → F) →ₗ[F] K)
    {H : Type*} [AddCommGroup H] [Module F H]
    (T : ∀ i, H →ₗ[F] (Fin (a i) → F))
    (onto : ∀ i, r i < a i → Function.Surjective (T i))
    (eval : ∀ _i : ι, H → K →ₗ[F] F)
    (ev : ∀ i v p, eval i v (pull i (Pi.single p 1)) = T i v p)
    {E : Type*} [AddCommGroup E] [Module L E]
    (V : Submodule L E) (c : ℕ → E) (hzero : c 0 ∈ V)
    (R : ∀ j, E →ₗ[L] (Fin (a j) → L))
    (hR : ∀ y ∈ V, ∀ j, R j y ∈ Submodule.span L (Set.range fun i => M j i))
    (φ : K →ₐ[F] PowerSeries L) (f : PowerSeries L)
    (hs : PowerSeries.coeff 0 f ≠ 0) (hw : PowerSeries.coeff 1 (φ t) ≠ 0)
    (hconst : PowerSeries.constantCoeff.comp φ.toRingHom = algebraMap K L)
    (series : ∀ j p n, R j (differentialCoeffs c n) p =
      PowerSeries.coeff n (f * φ (pull j (Pi.single p 1)))) :
    ExactIntegralOrder V c 1 ∨ ExactIntegralOrder V c 2 := by
  refine tower1549Tangent r a e M h hk D t ht deficient pull ?_ V c hzero R hR
    φ.toRingHom f hs hw ?_ ?_ series
  · intro i hi
    apply Fintype.linearIndependent_iff.mpr
    intro coeff hc j
    obtain ⟨v,hv⟩ := onto i hi (Pi.single j 1)
    have hj := congrArg (eval i v) hc
    simpa [map_sum, map_smul, ev, hv, Pi.single_apply] using hj
  · intro x
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact DFunLike.congr_fun hconst x
  · intro a
    change PowerSeries.coeff 1 (φ (algebraMap F K a)) = 0
    rw [φ.commutes, IsScalarTower.algebraMap_apply F L (PowerSeries L)]
    simp [PowerSeries.algebraMap_eq]

#print axioms tower1558Pairing
end Q484.Curve
