import JActualGridSample

namespace Q484.OnePlaceFull
set_option maxRecDepth 8192

theorem actualCartesianGrid {U m ℓ d₁ : ℕ} {scale radius a b c : ℝ}
    {P V : Type*} [Fintype V] [DecidableEq V]
    (offset : P → V → ℤ) (hr : 1 ≤ radius) (hs : 0 ≤ scale)
    (hu : (U : ℝ) ≤ radius ^ a)
    (hd : ((m : ℝ) * ℓ + 2) * d₁ ≤ scale * radius ^ b)
    (hc : a * 100 + b ≤ c) :
    ∃ size : ℕ, ∃ grid : P → V → Fin size → ℤ,
      (∀ v i, Function.Injective (grid v i)) ∧
      U ^ 100 * ((m * ℓ + 2) * d₁) < size ∧
      size = ⌊scale * radius ^ c⌋₊ + 1 ∧
      (∀ v i t, |(grid v i t : ℝ)| ≤ |(offset v i : ℝ)| + scale * radius ^ c) ∧
      (∀ v, (Finset.univ.image
        (fun t : V → Fin size => fun i => grid v i (t i))).card =
          size ^ Fintype.card V) := by
  obtain ⟨size, grid, hinj, hsize, hfloor, hgrid⟩ :=
    n3_grid_floor_translate (U := U) (m := m) (ℓ := ℓ) (d₁ := d₁)
      offset hr hs hu hd hc
  refine ⟨size, grid, hinj, hsize, hfloor, ?_, ?_⟩
  · intro v i t
    have ht : t.val < ⌊scale * radius ^ c⌋₊ + 1 := lt_of_lt_of_eq t.isLt hfloor
    have hraw : 0 ≤ scale * radius ^ c :=
      mul_nonneg hs (Real.rpow_nonneg (zero_le_one.trans hr) _)
    rw [hgrid, Int.cast_add, Int.cast_natCast]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact (Nat.cast_le.mpr (Nat.le_of_lt_succ ht)).trans (Nat.floor_le hraw)
  · intro v
    have hi : Function.Injective (fun t : V → Fin size => fun i => grid v i (t i)) := by
      intro s t h
      funext i
      exact hinj v i (congrFun h i)
    rw [Finset.card_image_of_injective _ hi, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin]

end Q484.OnePlaceFull
