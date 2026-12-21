import JActualTowerNextPivot
namespace Q484.Curve
open Module
universe u

theorem tower1431RatioJets {ι F V : Type*} {K L : Type u}
    [Fintype ι] [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (r a : ι → ℕ) (value deriv : ι → V)
    (i : ι) (hi : r i < a i) (hne : value i ≠ 0)
    (u v : V →ₗ[K] K)
    (D : Derivation F K K)
    (constants : ∀ z : K, D z = 0 → ∃ c : F, z = algebraMap F K c)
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
  refine towerNextPivotJets r a value deriv i hi hne u v ?_
  intro ha
  rw [hu, hv]
  let x := u (value i)
  let y := v (value i)
  change x * D y - y * D x ≠ 0
  have h : ∀ c d : F, algebraMap F K c * x + algebraMap F K d * y = 0 →
      c = 0 ∧ d = 0 := indep ha
  have hx : x ≠ 0 := by
    intro hz
    exact one_ne_zero (h 1 0 (by simp [hz])).1
  have hd : D (y / x) ≠ 0 := by
    intro hz
    obtain ⟨c, hc⟩ := constants _ hz
    have hy : y = algebraMap F K c * x := (div_eq_iff hx).mp hc
    exact one_ne_zero (h (-c) 1 (by rw [map_neg, map_one, one_mul, neg_mul, ← hy, neg_add_cancel])).2
  have hm : y / x * x = y := div_mul_cancel₀ y hx
  have hp : D y = y / x * D x + x * D (y / x) := by
    calc
      D y = D (y / x * x) := congrArg D hm.symm
      _ = _ := by rw [D.leibniz]; simp only [smul_eq_mul]
  have hid : x * D y - y * D x = x * x * D (y / x) := by
    rw [hp]
    calc
      _ = (y / x * x - y) * D x + x * x * D (y / x) := by ring
      _ = _ := by rw [hm]; ring
  rw [hid]
  exact mul_ne_zero (mul_ne_zero hx hx) hd

#print axioms tower1431RatioJets
end Q484.Curve
