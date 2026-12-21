import JZGeoLocal
import Q484.Local.GroupRankNormalized
open NumberField Q484.Local
namespace Q484.Refs25
theorem geo_fw_normalized_bound {K : Type} [Field K] [NumberField K]
    (v : FinitePlace K) (x : K) (p P r : ℝ) (hp : 1 < p)
    (hr : r ≤ 1)
    (hx : v x ≤ r * (p ^ ⌊P / (3 * (Real.log p / Real.log 2))⌋) ^ groupRankDegree v) :
    groupRankAbs v x ≤ (2 : ℝ) ^ (P / 3) := by
  apply geo_local_dyadic_bound P p (groupRankDegree v) (v x) hp (groupRankDegree_pos v)
  · rw [← FinitePlace.norm_embedding_eq v]
    exact norm_nonneg _
  · exact hx.trans (mul_le_of_le_one_left
      (Real.rpow_pos_of_pos (zpow_pos (zero_lt_one.trans hp) _) _).le hr)

theorem geo_fw_selected_cost {K : Type} [Field K] [NumberField K]
    (s : Finset (FinitePlace K)) (P p D a : ℝ)
    (hP : 0 ≤ P) (hp : 1 < p) (hD : 0 < D)
    (hs : D ^ (-a) ≤ ∑ v ∈ s, groupRankDegree v / Module.finrank ℚ K) :
    D ^ (-a) * (P / 3 * Real.log 2 - Real.log p) ≤
      ∑ v ∈ s, groupRankDegree v / Module.finrank ℚ K *
        ((⌊P / (3 * (Real.log p / Real.log 2))⌋ : ℤ) * Real.log p) := by
  exact geo_selected_log_drop s (fun v => groupRankDegree v / Module.finrank ℚ K)
    P p D a hP hp hD (fun v _ => div_nonneg (groupRankDegree_pos v).le (Nat.cast_nonneg _)) hs
#print axioms geo_fw_normalized_bound
#print axioms geo_fw_selected_cost
end Q484.Refs25
