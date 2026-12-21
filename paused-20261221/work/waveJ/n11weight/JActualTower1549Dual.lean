import JActualTower1535Series
namespace Q484.Curve
universe u
theorem tower1549Dual {ι F : Type*} {K L : Type u}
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
    (dual : ∀ i, r i < a i → Fin (a i) → K →ₗ[F] F)
    (pair : ∀ i (hi : r i < a i) (j k : Fin (a i)),
      dual i hi j (pull i (Pi.single k 1)) = if j = k then 1 else 0)
    {E : Type*} [AddCommGroup E] [Module L E]
    (V : Submodule L E) (c : ℕ → E) (hzero : c 0 ∈ V)
    (R : ∀ j, E →ₗ[L] (Fin (a j) → L))
    (hR : ∀ y ∈ V, ∀ j, R j y ∈ Submodule.span L (Set.range fun i => M j i))
    (φ : K →+* PowerSeries L) (f : PowerSeries L) (w : L)
    (hs : PowerSeries.coeff 0 f ≠ 0) (hw : w ≠ 0)
    (hφ0 : ∀ x, PowerSeries.coeff 0 (φ x) = algebraMap K L x)
    (hφ1 : ∀ x, PowerSeries.coeff 1 (φ x) = w * algebraMap K L (D x))
    (series : ∀ j p n, R j (differentialCoeffs c n) p =
      PowerSeries.coeff n (f * φ (pull j (Pi.single p 1)))) :
    ExactIntegralOrder V c 1 ∨ ExactIntegralOrder V c 2 := by
  refine tower1535Series r a e M h hk D t ht deficient pull ?_ V c hzero R hR φ f w
    hs hw hφ0 hφ1 series
  intro i hi
  apply Fintype.linearIndependent_iff.mpr
  intro coeff hc j
  have hj := congrArg (dual i hi j) hc
  simpa [map_sum, map_smul, pair] using hj

#print axioms tower1549Dual
end Q484.Curve
