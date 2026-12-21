import JPTowerChart

namespace Q484.CompareFull.Split
open scoped Classical

theorem singleTowerPaidChart46UnionRows {J G F K : Type} [Fintype J] [Fintype G]
    [Field F] [Field K] [DecidableEq G] [DecidableEq (J × G)] {R : ℝ} (hr : 8 ≤ R)
    {c s : ℕ} (hc : 2 + 2*(c:ℝ) + 4*(s:ℝ) ≤ R)
    (arch bad : Finset G)
    (ha : arch.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card G)
    (hb : bad.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card G)
    (σ : F →+* K) (A lift T : Matrix (J × G) (J × G) F)
    (Dstar : Matrix (J × G) (J × G) K)
    (good : ∀ i j, i.2 ∉ arch → i.2 ∉ bad → A.map σ i j = Dstar i j)
    (hl : (lift.rank : ℝ)*R^31 ≤
      ((Fintype.card J * (Fintype.card G / ⌊R⌋₊^40) : ℕ) : ℝ)*R^31 +
      (Fintype.card (J × G) : ℝ)*(2*(c:ℝ)+2*(s:ℝ)))
    (ht : ((1-T).rank : ℝ)*R^31 ≤ (Fintype.card (J × G) : ℝ)*(2*(s:ℝ))) :
    (lift.rank : ℝ) + ((1-T).rank : ℝ) +
      ((Finset.univ.filter (fun i : J × G => (A.map σ - Dstar) i ≠ 0)).card : ℝ) ≤
      (Fintype.card (J × G) : ℝ) / R^30 := by
  have count : (arch ∪ bad).card * ⌊R⌋₊ ^ 40 ≤ 2 * Fintype.card G := by
    refine le_trans (Nat.mul_le_mul_right _ (Finset.card_union_le arch bad)) ?_
    rw [Nat.add_mul, two_mul]
    exact Nat.add_le_add ha hb
  have hs := singleTowerExceptionalRowSupport (fun _ : Unit => arch ∪ bad) () σ A Dstar
    (fun i j h => good i j (fun hx => h (Finset.mem_union.mpr (.inl hx)))
      (fun hx => h (Finset.mem_union.mpr (.inr hx))))
  apply le_trans _ (singleTowerPaidChart46Budget hr hc (arch ∪ bad) count lift T hl ht)
  refine add_le_add le_rfl (Nat.cast_le.mpr ?_)
  rw [← Finset.card_univ, ← Finset.card_product]
  apply Finset.card_le_card
  intro i hi
  exact hs (show i ∈ Function.support (fun i => (A.map σ - Dstar) i) from
    (Finset.mem_filter.mp hi).2)

end Q484.CompareFull.Split
