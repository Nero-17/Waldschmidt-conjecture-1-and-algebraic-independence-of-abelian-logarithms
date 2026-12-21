import JActualTowerNextJets
namespace Q484.Curve
open Module
universe u

theorem towerNextPivotJets {ι F V : Type*} {K L : Type u}
    [Fintype ι] [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (r a : ι → ℕ) (value deriv : ι → V)
    (i : ι) (hi : r i < a i) (hne : value i ≠ 0)
    (u v : V →ₗ[K] K)
    (minor : 2 ≤ a i → u (value i) * v (deriv i) - v (value i) * u (deriv i) ≠ 0) :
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
  have independent : 2 ≤ a i → deriv i ∉ Submodule.span K {value i} := by
    intro ha hm
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
    apply minor ha
    rw [← hc, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  refine towerNextJets r a value deriv i hi hne independent hs x hx hk free ?_
  intro j p q
  obtain ⟨c, b, w, hc, he⟩ := rows j p q
  refine ⟨c⁻¹ * b, fun t => -(c⁻¹ * w t), ?_⟩
  calc
    x ⟨j, p, q⟩ = algebraMap K L c⁻¹ * (algebraMap K L c * x ⟨j, p, q⟩) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
    _ = _ := by
      rw [he, mul_sub, Finset.mul_sum]
      simp only [map_mul, map_neg, neg_mul,
        Finset.sum_neg_distrib, sub_eq_add_neg, mul_assoc] <;> rfl

#print axioms towerNextPivotJets
end Q484.Curve
