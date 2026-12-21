import JActualAppWeightedCost
namespace Q484.Spectral
open Real

theorem actualNodeCount29 {J : Type} [Fintype J] [Nonempty J]
    {L n m : ℕ} {U A B : ℝ} (hU : 1 ≤ U)
    (hL : L ≤ 2^n) (hJ : Fintype.card J ≤ 2^m)
    (hn : (n : ℝ) ≤ A*U) (hm : (m : ℝ) ≤ B*U) :
    ∃ N : ℕ, L ≤ 2^N ∧ Fintype.card J ≤ 2^N ∧
      1 ≤ max 1 (max A B)*U ∧ (N : ℝ) ≤ max 1 (max A B)*U ∧
      ∀ a : ℝ, 0 ≤ a → a ≤ 2 →
        a * (log (Fintype.card ((Fin (2*L+1) × Bool) × J)) / log 2) ≤
          10*(max 1 (max A B)*U) := by
  have hu : 0 ≤ U := zero_le_one.trans hU
  have hlarge : 1 ≤ max 1 (max A B)*U :=
    hU.trans (le_mul_of_one_le_left hu (le_max_left _ _))
  have hN : ((max n m : ℕ) : ℝ) ≤ max 1 (max A B)*U := by
    rw [Nat.cast_max]
    exact max_le (hn.trans (mul_le_mul_of_nonneg_right
      ((le_max_left A B).trans (le_max_right _ _)) hu))
      (hm.trans (mul_le_mul_of_nonneg_right
      ((le_max_right A B).trans (le_max_right _ _)) hu))
  have hl := hL.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left n m))
  have hj := hJ.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right n m))
  exact ⟨max n m,hl,hj,hlarge,hN,fun _ ha ha2 => actualWeightedCount29 hl hj ha ha2 hlarge hN⟩

#print axioms actualNodeCount29
end Q484.Spectral
