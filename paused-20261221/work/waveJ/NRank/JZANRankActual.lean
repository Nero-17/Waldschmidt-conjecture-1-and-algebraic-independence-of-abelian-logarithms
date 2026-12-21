import JTNRankRank
namespace Q484.JTNRank
theorem actual_power_left {K : Type} [Field K] (s d t : ℕ)
    (A : Matrix (Fin t → Fin 3 → Fin s → Fin 2) (Fin t → Fin 2 → Fin d) K)
    (h : (d ^ 2) ^ t < (2 ^ (3 * s)) ^ t) :
    (2 ^ (3 * s)) ^ t - (d ^ 2) ^ t ≤
      Module.finrank K (LinearMap.ker A.transpose.toLin') ∧
    ∃ x : (Fin t → Fin 3 → Fin s → Fin 2) → K, x ≠ 0 ∧ Matrix.vecMul x A = 0 := by
  classical
  have hr : Fintype.card (Fin t → Fin 3 → Fin s → Fin 2) = (2 ^ (3 * s)) ^ t := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    rw [← pow_mul 2 s 3, Nat.mul_comm s 3]
  have hc : Fintype.card (Fin t → Fin 2 → Fin d) = (d ^ 2) ^ t := by
    simp only [Fintype.card_fun, Fintype.card_fin]
  have hk := kernel_lower A.transpose
  rw [hr, hc] at hk
  obtain ⟨x, hx, hz⟩ := common_relation A.transpose (by rw [hr, hc]; exact h)
  refine ⟨hk, x, hx, ?_⟩
  funext j
  change (∑ i, x i * A i j) = (0 : K)
  simpa only [Matrix.transpose_apply, mul_comm] using hz j
end Q484.JTNRank
