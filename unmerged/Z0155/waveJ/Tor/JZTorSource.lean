import JSTorRates

namespace Q484.Local

theorem fwSourceUnion920 {Grid : Type} [Fintype Grid] [DecidableEq Grid]
    (B D : Finset Grid) {N C K ε : ℝ} (hN : 1 ≤ N) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hb : (B.card : ℝ) ≤ C / N ^ 2 * Fintype.card Grid)
    (hd : (D.card : ℝ) ≤ K / N ^ ε * Fintype.card Grid) :
    ((B ∪ D).card : ℝ) ≤ (C + K) / N ^ min 2 ε * Fintype.card Grid := by
  have hp : 0 < N := by linarith
  have h₂ : N ^ min 2 ε ≤ N ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hN
    exact (min_le_left _ _).trans (by norm_num)
  have he := Real.rpow_le_rpow_of_exponent_le hN (min_le_right (2 : ℝ) ε)
  have hu : ((B ∪ D).card : ℝ) ≤ B.card + (D.card : ℝ) := by
    exact_mod_cast Finset.card_union_le B D
  refine (hu.trans (add_le_add hb hd)).trans ?_
  rw [← add_mul, add_div]
  exact mul_le_mul_of_nonneg_right (add_le_add
    (div_le_div_of_nonneg_left hC (by positivity) h₂)
    (div_le_div_of_nonneg_left hK (by positivity) he)) (by positivity)

theorem fwSourceBudget920 {Grid I : Type} [Fintype Grid] [DecidableEq Grid]
    (B D : I → Finset Grid) {N C K ε : ℝ} (hN : 1 ≤ N) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hb : ∀ i, ((B i).card : ℝ) ≤ C / N ^ 2 * Fintype.card Grid)
    (hd : ∀ i, ((D i).card : ℝ) ≤ K / N ^ ε * Fintype.card Grid) :
    ∃ M : ℕ, (∀ i, (B i ∪ D i).card ≤ M) ∧
      (M : ℝ) / Fintype.card Grid ≤ (C + K) / N ^ min 2 ε := by
  have hp : 0 < N := by linarith
  obtain ⟨hm, _, hr⟩ := fwProjectedFloorBudget (fun i => B i ∪ D i)
    ((C + K) / N ^ min 2 ε) (by positivity)
    (fun i => fwSourceUnion920 (B i) (D i) hN hC hK (hb i) (hd i))
  exact ⟨_, hm, hr⟩

end Q484.Local
