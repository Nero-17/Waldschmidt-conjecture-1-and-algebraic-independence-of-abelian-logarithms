import JZTowerSeries

namespace Q484.HeightGrid

theorem towerMultiplyError {G K : Type} [AddCommGroup G] [NormedField K]
    (H : AddSubgroup G) (coord : G → K)
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (origin : coord 0 = 0)
    (addLaw : ∀ x ∈ H, ∀ y ∈ H,
      ‖coord (x + y) - (coord x + coord y)‖ ≤
        (max ‖coord x‖ ‖coord y‖) ^ 2)
    (z : G) (hz : z ∈ H) (unit : ‖coord z‖ ≤ 1) (n : ℕ) :
    ‖coord (n • z)‖ ≤ ‖coord z‖ ∧
      ‖coord (n • z) - (n : K) * coord z‖ ≤ ‖coord z‖ ^ 2 := by
  induction n with
  | zero => simp [origin, norm_nonneg, sq_nonneg]
  | succ n ih =>
    have he := addLaw (n • z) (H.nsmul_mem hz n) z hz
    rw [max_eq_right ih.1] at he
    rw [succ_nsmul, Nat.cast_succ]
    constructor
    · have hsq : ‖coord z‖ ^ 2 ≤ ‖coord z‖ := by
        rw [sq]
        exact mul_le_of_le_one_right (norm_nonneg _) unit
      have hsum := (ultra (coord (n • z)) (coord z)).trans (max_le ih.1 le_rfl)
      have h := (ultra (coord (n • z + z) - (coord (n • z) + coord z))
        (coord (n • z) + coord z)).trans (max_le (he.trans hsq) hsum)
      rwa [sub_add_cancel] at h
    · rw [show coord (n • z + z) - ((n : K) + 1) * coord z =
          (coord (n • z + z) - (coord (n • z) + coord z)) +
          (coord (n • z) - (n : K) * coord z) by ring]
      exact (ultra _ _).trans (max_le he ih.2)

theorem towerAddLawNoTorsion {G K : Type} [AddCommGroup G] [NormedField K]
    (N : ℕ) (H : AddSubgroup G) (coord : G → K)
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (origin : coord 0 = 0) (zero : ∀ z ∈ H, coord z = 0 → z = 0)
    (ball : ∀ z ∈ H, ‖coord z‖ < ‖(N : K)‖)
    (addLaw : ∀ x ∈ H, ∀ y ∈ H,
      ‖coord (x + y) - (coord x + coord y)‖ ≤
        (max ‖coord x‖ ‖coord y‖) ^ 2) :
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
  have he := (towerMultiplyError H coord ultra origin addLaw z hz
    ((ball z hz).le.trans (hcast N)) N).2
  rwa [hn, origin, zero_sub, norm_neg] at he

end Q484.HeightGrid
