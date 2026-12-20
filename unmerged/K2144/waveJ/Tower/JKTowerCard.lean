import JTowerSupport

namespace Q484.CompareFull.Split
open scoped Classical

theorem singleTowerNonzeroRowsCard {J G F K : Type} [Fintype J] [Fintype G]
    [Field F] [Field K] {R : ℝ} (hr : 8 ≤ R) (exc : Finset G)
    (count : exc.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card G)
    (σ : F →+* K) (A : Matrix (J × G) (J × G) F)
    (Dstar : Matrix (J × G) (J × G) K)
    (good : ∀ i j, i.2 ∉ exc → A.map σ i j = Dstar i j) :
    (Finset.univ.filter (fun i : J × G => (A.map σ - Dstar) i ≠ 0)).card ≤
      Fintype.card J * (Fintype.card G / ⌊R⌋₊ ^ 40) := by
  have hfloor : 0 < ⌊R⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hdiv := (Nat.le_div_iff_mul_le (pow_pos hfloor 40)).mpr count
  have hs := singleTowerExceptionalRowSupport (fun _ : Unit => exc) () σ A Dstar good
  refine le_trans (b := ((Finset.univ : Finset J) ×ˢ exc).card) ?_ ?_
  · apply Finset.card_le_card
    intro i hi
    exact hs (show i ∈ Function.support (fun i => (A.map σ - Dstar) i) from
      (Finset.mem_filter.mp hi).2)
  · rw [Finset.card_product, Finset.card_univ]
    exact Nat.mul_le_mul_left _ hdiv

end Q484.CompareFull.Split
