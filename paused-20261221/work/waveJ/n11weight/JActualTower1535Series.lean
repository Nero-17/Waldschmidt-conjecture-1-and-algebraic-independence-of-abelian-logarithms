import JActualTower1512Order
namespace Q484.Curve
universe u
private theorem tower1535Injective {F K : Type*} [Field F] [Field K] [Algebra F K]
    {n : ℕ} (pull : (Fin n → F) →ₗ[F] K)
    (h : LinearIndependent F (fun p : Fin n => pull (Pi.single p 1))) :
    Function.Injective pull := by
  have hexpand (f : Fin n → F) :
      ∑ p : Fin n, f p • (Pi.single p (1 : F) : Fin n → F) = f := by
    funext j
    rw [Finset.sum_apply]
    simp [Pi.single_apply]
  intro f g hfg
  have hz : ∑ p : Fin n, (f - g) p • pull (Pi.single p 1) = 0 := by
    calc
      _ = pull (∑ p : Fin n, (f - g) p • (Pi.single p (1 : F) : Fin n → F)) := by
        rw [map_sum]
        simp only [map_smul]
      _ = 0 := by rw [hexpand, map_sub, hfg, sub_self]
  exact sub_eq_zero.mp (funext (Fintype.linearIndependent_iff.mp h (f - g) hz))

theorem tower1535Series {ι F : Type*} {K L : Type u}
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
    (ind : ∀ i, r i < a i → LinearIndependent F (fun p : Fin (a i) => pull i (Pi.single p 1)))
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
  refine tower1512Order r a e M h hk D t ht deficient pull
    (fun j hj => tower1535Injective _ (ind j hj)) V c hzero R hR
    (PowerSeries.coeff 0 f) (PowerSeries.coeff 0 f * w) (PowerSeries.coeff 1 f)
    hs (mul_ne_zero hs hw) ?_ ?_
  · intro j p
    have hzero' : Finset.HasAntidiagonal.antidiagonal (0 : ℕ) = {(0, 0)} := by decide
    rw [series, PowerSeries.coeff_mul, hzero', Finset.sum_singleton]
    simp only [hφ0]
  · intro j p
    have hone : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
    rw [series, PowerSeries.coeff_mul, hone, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [hφ0, hφ1, mul_assoc]

#print axioms tower1535Series
end Q484.Curve
