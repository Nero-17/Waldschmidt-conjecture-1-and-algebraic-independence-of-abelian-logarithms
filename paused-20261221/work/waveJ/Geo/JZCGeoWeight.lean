import JWGeoFloor
import BallNormalization

namespace Q484.Refs25
open NumberField Q484.Local Module
open scoped Classical
variable {K : Type} [Field K] [NumberField K]

theorem geo_finite_truncated_gain (s S : Finset (FinitePlace K)) (hs : S ⊆ s)
    (g : FinitePlace K → ℝ) (P p D a : ℝ) (hp : 1 < p) (hD : 0 < D)
    (hP : 0 ≤ P)
    (hm : D ^ (-a) ≤ ∑ v ∈ S, groupRankDegree v / finrank ℚ K)
    (hsel : ∀ v ∈ S, g v = p ^ ⌊P / (3 * (Real.log p / Real.log 2))⌋)
    (hrest : ∀ v ∈ s, v ∉ S → 1 ≤ g v) :
    D ^ (-a) * (P / 3 * Real.log 2 - Real.log p) ≤
      ∑ v ∈ s, groupRankDegree v / finrank ℚ K * Real.log (g v) := by
  have hw (v : FinitePlace K) : 0 ≤ groupRankDegree v / finrank ℚ K :=
    div_nonneg (groupRankDegree_pos v).le (Nat.cast_nonneg _)
  have hl := Real.log_pos hp
  have h₂ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hk : 0 ≤ ⌊P / (3 * (Real.log p / Real.log 2))⌋ :=
    Int.floor_nonneg.mpr (by positivity)
  have hk' : 0 ≤ (⌊P / (3 * (Real.log p / Real.log 2))⌋ : ℤ) * Real.log p :=
    mul_nonneg (Int.cast_nonneg hk) hl.le
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun v hv hn => mul_nonneg (hw v) (Real.log_nonneg (hrest v hv hn))))
  refine le_trans ((mul_le_mul_of_nonneg_left (geo_binary_floor_bounds P p hp).1
    (Real.rpow_pos_of_pos hD (-a)).le).trans
    (mul_le_mul_of_nonneg_right hm hk')) ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro v hv
  rw [hsel v hv, Real.log_zpow]

theorem geo_finite_truncated_total (s S : Finset (FinitePlace K)) (hs : S ⊆ s)
    (r g : FinitePlace K → ℝ) (P p D a : ℝ) (hp : 1 < p) (hD : 0 < D)
    (hP : 0 ≤ P) (hr : ∀ v ∈ s, 0 < r v)
    (hm : D ^ (-a) ≤ ∑ v ∈ S, groupRankDegree v / finrank ℚ K)
    (hsel : ∀ v ∈ S, g v = p ^ ⌊P / (3 * (Real.log p / Real.log 2))⌋)
    (hrest : ∀ v ∈ s, v ∉ S → 1 ≤ g v) :
    (∑ v ∈ s, groupRankDegree v / finrank ℚ K * Real.log (r v)) +
      D ^ (-a) * (P / 3 * Real.log 2 - Real.log p) ≤
      ∑ v ∈ s, groupRankDegree v / finrank ℚ K * Real.log (r v * g v) := by
  refine le_trans (add_le_add le_rfl
    (geo_finite_truncated_gain s S hs g P p D a hp hD hP hm hsel hrest)) ?_
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v hv
  have hg : 0 < g v := by
    by_cases h : v ∈ S
    · rw [hsel v h]
      exact zpow_pos (zero_lt_one.trans hp) _
    · exact zero_lt_one.trans_le (hrest v hv h)
  rw [Real.log_mul (hr v hv).ne' hg.ne', mul_add]

end Q484.Refs25
