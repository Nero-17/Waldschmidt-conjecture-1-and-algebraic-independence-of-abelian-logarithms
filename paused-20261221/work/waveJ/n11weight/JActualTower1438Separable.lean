import JActualTower1431Ratio
import Q484.Curve.CurveConstants
namespace Q484.Curve
open Module
universe u

theorem tower1438SeparableJets {ι F V : Type*} {K L : Type u}
    [Fintype ι] [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (r a : ι → ℕ) (value deriv : ι → V)
    (i : ι) (hi : r i < a i) (hne : value i ≠ 0)
    (u v : V →ₗ[K] K)
    (D : Derivation F K K)
    [IsAlgClosed F] [CharZero K] (t : K) (ht : D t = 1)
    (hu : u (deriv i) = D (u (value i))) (hv : v (deriv i) = D (v (value i)))
    (indep : 2 ≤ a i → ∀ c d : F,
      algebraMap F K c * u (value i) + algebraMap F K d * v (value i) = 0 →
      c = 0 ∧ d = 0) :
    let s := fun j => finrank K (Submodule.span K {value j, deriv j})
    ∀ (hs : ∀ j, s j ≤ r j)
      (x : (Σ j, Fin (r j) × Fin (a j - r j)) → L)
      (_ : AlgebraicIndependent F x) (_ : Algebra.trdeg F K ≤ 1)
      (free : ∀ j, Fin (r j - s j) → Fin (r j)),
      (∀ j (p : Fin (r j)) (q : Fin (a j - r j)),
        ∃ (c b : K) (w : Fin (r j - s j) → K), c ≠ 0 ∧
          algebraMap K L c * x ⟨j, p, q⟩ = algebraMap K L b -
            ∑ t, algebraMap K L (w t) * x ⟨j, free j t, q⟩) → False := by
  intro s hs x hx hk free rows
  have hD : D ≠ 0 := by
    intro h
    rw [h] at ht
    exact zero_ne_one (by simpa using ht : (0 : K) = 1)
  exact tower1431RatioJets r a value deriv i hi hne u v D
    (curve_derivation_constants hk D hD) hu hv indep hs x hx hk free rows

#print axioms tower1438SeparableJets
end Q484.Curve
