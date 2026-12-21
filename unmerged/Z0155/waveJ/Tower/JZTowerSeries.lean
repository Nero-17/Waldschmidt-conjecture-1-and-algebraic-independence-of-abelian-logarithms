import JZTowerExpansion

namespace Q484.HeightGrid

theorem towerIntegralSeriesBound {K : Type} [NormedField K]
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (a : ℕ → K) (T g : K) (integral : ∀ i, ‖a i‖ ≤ 1)
    (unit : ‖T‖ ≤ 1) (sum : HasSum (fun i => a i * T ^ i) g) :
    ‖g‖ ≤ 1 := by
  change Filter.Tendsto (fun S : Finset ℕ => ∑ i ∈ S, a i * T ^ i)
    Filter.atTop (nhds g) at sum
  exact le_of_tendsto sum.norm (Filter.Eventually.of_forall fun S =>
    towerIntegralPolynomialBound ultra a S T (fun i _ => integral i) unit)

theorem towerIntegralSeriesHasSum {K : Type} [NormedField K] [CompleteSpace K]
    (a : ℕ → K) (T : K) (integral : ∀ i, ‖a i‖ ≤ 1)
    (small : ‖T‖ < 1) :
    HasSum (fun i => a i * T ^ i) (∑' i, a i * T ^ i) := by
  have hs : Summable (fun i : ℕ => a i * T ^ i) := by
    refine Summable.of_norm_bounded
      (summable_geometric_of_lt_one (norm_nonneg T) small) ?_
    intro i
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg T) i) (integral i)
  exact hs.hasSum

theorem towerIntegralSeriesNoTorsion {G K : Type} [AddCommGroup G] [NormedField K]
    [CompleteSpace K] (N : ℕ) (H : AddSubgroup G) (coord : G → K)
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (origin : coord 0 = 0) (zero : ∀ z ∈ H, coord z = 0 → z = 0)
    (ball : ∀ z ∈ H, ‖coord z‖ < ‖(N : K)‖)
    (a : ℕ → K) (integral : ∀ i, ‖a i‖ ≤ 1)
    (expansion : ∀ z ∈ H, coord (N • z) =
      (N : K) * coord z + coord z ^ 2 * (∑' i, a i * coord z ^ i)) :
    ∀ z ∈ H, N • z = 0 → z = 0 := by
  refine towerFormalNoTorsion N H coord zero ball ?_
  intro z hz hn
  have hcast : ∀ n : ℕ, ‖(n : K)‖ ≤ 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (ultra _ _).trans (max_le ih (le_of_eq norm_one))
  have small := (ball z hz).trans_le (hcast N)
  have hg := towerIntegralSeriesBound ultra a (coord z) _ integral small.le
    (towerIntegralSeriesHasSum a (coord z) integral small)
  have h := expansion z hz
  rw [hn, origin] at h
  rw [eq_neg_of_add_eq_zero_left h.symm, norm_neg, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) hg

end Q484.HeightGrid
