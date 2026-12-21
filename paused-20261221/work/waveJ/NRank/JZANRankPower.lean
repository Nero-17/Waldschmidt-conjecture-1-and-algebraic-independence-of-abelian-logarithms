import Mathlib
namespace Q484.JTNRank
theorem originPower_sq_le {F : Type} [Field F] (σ : F →+* ℂ) (s d t : ℕ)
    (original : Matrix (Fin 3 → Fin s → Fin 2) (Fin 2 → Fin d) F)
    (originPower : ((Fin t → Fin 3 → Fin s → Fin 2) × (Fin t → Fin 2 → Fin d)) → F)
    (hA : ∀ j, originPower j = ∏ k, original (j.1 k) (j.2 k))
    (B : ℝ) (h : ∀ i k, ‖σ (original i k)‖ ≤ B) :
    (∑ j, ‖σ (originPower j)‖ ^ 2) ≤
      (((2 : ℝ) ^ (3 * s)) ^ t * ((d : ℝ) ^ 2) ^ t) * (B ^ t) ^ 2 := by
  calc
    _ ≤ ∑ _j : (Fin t → Fin 3 → Fin s → Fin 2) × (Fin t → Fin 2 → Fin d), (B ^ t) ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [hA, map_prod, norm_prod]
      calc
        _ ≤ ∏ _k : Fin t, B := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun k _ => h (j.1 k) (j.2 k))
        _ = B ^ t := by simp
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      rw [← pow_mul 2 s 3, Nat.mul_comm s 3]
      push_cast <;> rfl
end Q484.JTNRank
