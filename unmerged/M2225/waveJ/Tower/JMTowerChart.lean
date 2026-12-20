import JTowerSupport
import JLTowerBudget

namespace Q484.CompareFull.Split
open scoped Classical

theorem singleTowerChartRowsWithLift {J G F K : Type} [Fintype J] [Fintype G]
    [Field F] [Field K] [DecidableEq (J × G)] {R : ℝ} (hr : 8 ≤ R)
    {c s : ℕ} (hc : 2 + 2*(c:ℝ) + 4*(s:ℝ) ≤ R)
    (chart exc : Finset G) (sub : chart ⊆ exc)
    (count : exc.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card G)
    (σ : F →+* K) (A lift T : Matrix (J × G) (J × G) F)
    (Dstar : Matrix (J × G) (J × G) K)
    (good : ∀ i j, i.2 ∉ exc → A.map σ i j = Dstar i j)
    (hl : (lift.rank : ℝ)*R^31 ≤
      ((Fintype.card J * (Fintype.card G / ⌊R⌋₊^40) : ℕ) : ℝ)*R^31 +
      (Fintype.card (J × G) : ℝ)*(2*(c:ℝ)+2*(s:ℝ)))
    (ht : ((1-T).rank : ℝ)*R^31 ≤ (Fintype.card (J × G) : ℝ)*(2*(s:ℝ))) :
    (lift.rank : ℝ) + ((1-T).rank : ℝ) +
      ((Finset.univ.filter (fun i : J × G =>
        i.2 ∈ chart ∨ (A.map σ - Dstar) i ≠ 0)).card : ℝ) ≤
      (Fintype.card (J × G) : ℝ) / R^30 := by
  have hfloor : 0 < ⌊R⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hdiv := (Nat.le_div_iff_mul_le (pow_pos hfloor 40)).mpr count
  have hs := singleTowerExceptionalRowSupport (fun _ : Unit => exc) () σ A Dstar good
  apply le_trans _ (singleTowerBudgetWithReserve hr hc lift T hl ht).2
  refine add_le_add le_rfl ?_
  apply Nat.cast_le.mpr
  refine le_trans (b := ((Finset.univ : Finset J) ×ˢ exc).card) ?_ ?_
  · apply Finset.card_le_card
    intro i hi
    rcases (Finset.mem_filter.mp hi).2 with h | h
    · exact Finset.mem_product.mpr ⟨Finset.mem_univ _, sub h⟩
    · exact hs (show i ∈ Function.support (fun i => (A.map σ - Dstar) i) from h)
  · rw [Finset.card_product, Finset.card_univ]
    exact Nat.mul_le_mul_left _ hdiv

end Q484.CompareFull.Split
