import JActualTower1535Series
import Q484.Curve.DerivativeCompare
namespace Q484.Curve
universe u
theorem tower1549Tangent {ι F : Type*} {K L : Type u}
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
    (φ : K →+* PowerSeries L) (f : PowerSeries L)
    (hs : PowerSeries.coeff 0 f ≠ 0) (hw : PowerSeries.coeff 1 (φ t) ≠ 0)
    (hφ0 : ∀ x, PowerSeries.coeff 0 (φ x) = algebraMap K L x)
    (hbase : ∀ a : F, PowerSeries.coeff 1 (φ (algebraMap F K a)) = 0)
    (series : ∀ j p n, R j (differentialCoeffs c n) p =
      PowerSeries.coeff n (f * φ (pull j (Pi.single p 1)))) :
    ExactIntegralOrder V c 1 ∨ ExactIntegralOrder V c 2 := by
  have product (x y : K) : PowerSeries.coeff 1 (φ (x*y)) =
      algebraMap K L x * PowerSeries.coeff 1 (φ y) +
      algebraMap K L y * PowerSeries.coeff 1 (φ x) := by
    have hone : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0,1),(1,0)} := by decide
    rw [map_mul,PowerSeries.coeff_mul,hone,Finset.sum_insert (by decide),Finset.sum_singleton]
    simp only [hφ0]
    ring
  let δ : Derivation F K L := Derivation.mk'
    { toFun := fun x => PowerSeries.coeff 1 (φ x)
      map_add' := by intro x y; rw [map_add, map_add]
      map_smul' := by
        intro a x
        change PowerSeries.coeff 1 (φ (a • x)) = a • PowerSeries.coeff 1 (φ x)
        rw [Algebra.smul_def, product, hbase, mul_zero, add_zero, Algebra.smul_def,
          ← IsScalarTower.algebraMap_apply F K L] }
    (by
      intro x y
      change PowerSeries.coeff 1 (φ (x*y)) =
        x • PowerSeries.coeff 1 (φ y) + y • PowerSeries.coeff 1 (φ x)
      rw [product, Algebra.smul_def, Algebra.smul_def])
  exact tower1535Series r a e M h hk D t ht deficient pull ind V c hzero R hR φ f
    (PowerSeries.coeff 1 (φ t)) hs hw hφ0 (curve_derivative_compare hk D δ t ht) series

#print axioms tower1549Tangent
end Q484.Curve
