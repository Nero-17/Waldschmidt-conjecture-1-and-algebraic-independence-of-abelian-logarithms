import JTGeoValue
open NumberField
namespace Q484.Refs25
theorem JUGeo_enlarged_radius {K : Type} [Field K] [NumberField K]
    (v : FinitePlace K) (q : ℝ) (e : ℤ)
    (ht : ∃ t : K, t ≠ 0 ∧ v t = q⁻¹)
    (p : K) (hp : p ≠ 0) (hvp : v p ≤ 1) (n : ℕ) :
    ∃ x : K, x ≠ 0 ∧ v x = q ^ (-e) * (v p) ^ (-(n : ℤ)) ∧ q ^ (-e) ≤ v x := by
  obtain ⟨t, hn, hv⟩ := JTGeo_value_zpow v q e ht
  have hpos : 0 < v p := by
    rw [← FinitePlace.norm_embedding_eq v]
    exact norm_pos_iff.mpr ((map_ne_zero _).mpr hp)
  have hpow : v (p ^ (-(n : ℤ))) = (v p) ^ (-(n : ℤ)) := by
    rw [← FinitePlace.norm_embedding_eq v, ← FinitePlace.norm_embedding_eq v p, map_zpow₀, norm_zpow]
  refine ⟨t * p ^ (-(n : ℤ)), mul_ne_zero hn (zpow_ne_zero _ hp), ?_, ?_⟩
  · rw [map_mul, hv, hpow]
  · rw [map_mul, hpow, ← hv, zpow_neg, zpow_natCast]
    apply le_mul_of_one_le_right
    · rw [← FinitePlace.norm_embedding_eq v]
      exact norm_nonneg _
    · exact (one_le_inv₀ (pow_pos hpos n)).2 (pow_le_one₀ hpos.le hvp)
#print axioms JUGeo_enlarged_radius
end Q484.Refs25
