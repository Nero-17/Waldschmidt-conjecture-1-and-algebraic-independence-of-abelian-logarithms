import JN3GridDegree
namespace Q484.OnePlaceFull
set_option maxRecDepth 8192

theorem n3_grid_floor_translate {U m ℓ d₁ : ℕ} {scale radius a b c : ℝ}
    {P V : Type*} (offset : P → V → ℤ) (hr : 1 ≤ radius) (hs : 0 ≤ scale)
    (hu : (U : ℝ) ≤ radius ^ a)
    (hd : ((m : ℝ) * ℓ + 2) * d₁ ≤ scale * radius ^ b)
    (hc : a * 100 + b ≤ c) :
    ∃ size : ℕ, ∃ grid : P → V → Fin size → ℤ,
      (∀ v i, Function.Injective (grid v i)) ∧
      U ^ 100 * ((m * ℓ + 2) * d₁) < size ∧ size = ⌊scale * radius ^ c⌋₊ + 1 ∧
      ∀ v i t, grid v i t = offset v i + (t.val : ℤ) := by
  let size := ⌊scale * radius ^ c⌋₊ + 1
  let grid : P → V → Fin size → ℤ := fun v i t => offset v i + (t.val : ℤ)
  have hn : scale * radius ^ c < (size : ℝ) := by
    dsimp [size]
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  refine ⟨size, grid, ?_, n3_grid_degree_of_powers (U := U) (m := m) (ℓ := ℓ)
    (d₁ := d₁) (size := size) hr hs hu hd hc hn, rfl, fun _ _ _ => rfl⟩
  intro v i s t h
  apply Fin.ext
  have he : (s.val : ℤ) = (t.val : ℤ) := add_left_cancel
    (show offset v i + (s.val : ℤ) = offset v i + (t.val : ℤ) from h)
  exact_mod_cast he

end Q484.OnePlaceFull
