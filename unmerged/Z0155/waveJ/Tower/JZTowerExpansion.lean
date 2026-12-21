import JYTowerOrbit

namespace Q484.HeightGrid

theorem towerIntegralPolynomialBound {K : Type} [NormedField K]
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (a : ℕ → K) (S : Finset ℕ) (T : K)
    (integral : ∀ i ∈ S, ‖a i‖ ≤ 1) (unit : ‖T‖ ≤ 1) :
    ‖∑ i ∈ S, a i * T ^ i‖ ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    apply (ultra _ _).trans
    refine max_le ?_ (ih fun j hj => integral j (Finset.mem_insert_of_mem hj))
    rw [norm_mul, norm_pow]
    exact mul_le_one₀ (integral i (Finset.mem_insert_self _ _))
      (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) unit)

theorem towerIntegralExpansionNoTorsion {G K : Type} [AddCommGroup G] [NormedField K]
    (N : ℕ) (H : AddSubgroup G) (coord : G → K)
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (origin : coord 0 = 0) (zero : ∀ z ∈ H, coord z = 0 → z = 0)
    (ball : ∀ z ∈ H, ‖coord z‖ < ‖(N : K)‖)
    (a : ℕ → K) (S : Finset ℕ) (integral : ∀ i ∈ S, ‖a i‖ ≤ 1)
    (expansion : ∀ z ∈ H, coord (N • z) =
      (N : K) * coord z + coord z ^ 2 * (∑ i ∈ S, a i * coord z ^ i)) :
    ∀ z ∈ H, N • z = 0 → z = 0 := by
  refine towerFormalNoTorsion N H coord zero ball ?_
  intro z hz hn
  have hcast : ∀ n : ℕ, ‖(n : K)‖ ≤ 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (ultra _ _).trans (max_le ih (le_of_eq (norm_one : ‖(1 : K)‖ = 1)))
  have hg := towerIntegralPolynomialBound ultra a S (coord z) integral
    ((ball z hz).le.trans (hcast N))
  have h := expansion z hz
  rw [hn, origin] at h
  rw [eq_neg_of_add_eq_zero_left h.symm, norm_neg, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) hg

end Q484.HeightGrid
