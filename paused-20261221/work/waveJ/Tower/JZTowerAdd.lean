import JZTowerBall

namespace Q484.HeightGrid
open scoped Classical

variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem towerIntegralAddPartial (a : ℕ × ℕ → K)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hzero : a (0, 0) = 0)
    (x y : K) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (s : Finset (ℕ × ℕ)) :
    ‖∑ i ∈ s, a i * x ^ i.1 * y ^ i.2‖ ≤ max ‖x‖ ‖y‖ := by
  have term (i : ℕ × ℕ) :
      ‖a i * x ^ i.1 * y ^ i.2‖ ≤ max ‖x‖ ‖y‖ := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    have bx (n : ℕ) : ‖x‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hx
    have by' (n : ℕ) : ‖y‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hy
    rcases i with ⟨_ | m, n⟩
    · cases n with
      | zero =>
        simpa only [hzero, norm_zero, zero_mul] using
          (le_max_of_le_left (norm_nonneg x) : 0 ≤ max ‖x‖ ‖y‖)
      | succ n =>
        change ‖a (0, n+1)‖ * ‖x‖ ^ 0 * ‖y‖ ^ (n+1) ≤ _
        rw [pow_zero, mul_one, pow_succ, ← mul_assoc]
        exact (mul_le_of_le_one_left (norm_nonneg y)
          (mul_le_one₀ (ha _) (by positivity) (by' n))).trans (le_max_right _ _)
    · change ‖a (m+1, n)‖ * ‖x‖ ^ (m+1) * ‖y‖ ^ n ≤ _
      rw [pow_succ, ← mul_assoc]
      exact (mul_le_of_le_one_right (by positivity) (by' n)).trans
        ((mul_le_of_le_one_left (norm_nonneg x)
          (mul_le_one₀ (ha _) (by positivity) (bx m))).trans (le_max_left _ _))
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, norm_zero]
    exact le_max_of_le_left (norm_nonneg x)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (term i) ih)

theorem towerIntegralAddLimit (a : ℕ × ℕ → K)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hzero : a (0, 0) = 0)
    (x y z : K) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hs : HasSum (fun i : ℕ × ℕ => a i * x ^ i.1 * y ^ i.2) z) :
    ‖z‖ ≤ max ‖x‖ ‖y‖ := by
  have ht : Filter.Tendsto
      (fun s : Finset (ℕ × ℕ) => ∑ i ∈ s, a i * x ^ i.1 * y ^ i.2)
      Filter.atTop (nhds z) := hs
  exact le_of_tendsto ht.norm
    (Filter.Eventually.of_forall (towerIntegralAddPartial a ha hzero x y hx hy))

variable {G : Type} [AddCommGroup G]

def towerIntegralAddBall (N : ℕ) (D : AddSubgroup G) (T : G → K)
    (hN : 0 < ‖(N : K)‖) (h0 : T 0 = 0)
    (small : ∀ u ∈ D, ‖T u‖ ≤ 1)
    (a : ℕ × ℕ → K) (ha : ∀ i, ‖a i‖ ≤ 1) (hzero : a (0, 0) = 0)
    (hs : ∀ u ∈ D, ∀ v ∈ D,
      HasSum (fun i : ℕ × ℕ => a i * T u ^ i.1 * T v ^ i.2) (T (u + v)))
    (negBound : ∀ u ∈ D, ‖T (-u)‖ ≤ ‖T u‖) : AddSubgroup G :=
  towerStrictFormalBall N D T hN h0
    (fun u hu v hv => towerIntegralAddLimit a ha hzero (T u) (T v) _
      (small u hu) (small v hv) (hs u hu v hv)) negBound

#print axioms towerIntegralAddLimit
end Q484.HeightGrid
