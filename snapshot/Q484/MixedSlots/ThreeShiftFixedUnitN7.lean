import Q484.MixedSlots.ThreeShiftFixedRowsN7

namespace Q484.MixedSlots
open Q484.Crystal

theorem threeShiftFixedUnitN7 {F : Type} [NormedField F] [DecidableEq F]
    {N : ℕ} (unitNorm : ‖(N : F)‖ = 1)
    {G L : Type} {s : Finset G} {c : ℕ} {good : G → Prop}
    (model : L → WeierstrassCurve.Affine F)
    (P : ∀ l, G → (model l).Point)
    (rows : ∃ t : Finset G, t ⊆ s ∧ s.card ≤ t.card + 2*c ∧
      ∀ y ∈ t, good y ∧ ∀ l, P l y ≠ 0 ∧
        ‖(N : F)^2 * affineCoords (model l) (P l y) false‖ ≤ 1 ∧
        ‖(N : F)^3 * affineCoords (model l) (P l y) true‖ ≤ 1) :
    ∃ t : Finset G, t ⊆ s ∧ s.card ≤ t.card + 2*c ∧
      ∀ y ∈ t, good y ∧ ∀ l, P l y ≠ 0 ∧
        ∀ i : Bool, ‖affineCoords (model l) (P l y) i‖ ≤ 1 := by
  obtain ⟨t, sub, card, bounds⟩ := rows
  refine ⟨t, sub, card, ?_⟩
  intro y hy
  obtain ⟨ok, labels⟩ := bounds y hy
  refine ⟨ok, ?_⟩
  intro l
  obtain ⟨ne, hx, hy'⟩ := labels l
  refine ⟨ne, ?_⟩
  intro i
  cases i
  · simpa only [norm_mul, norm_pow, unitNorm, one_pow, one_mul] using hx
  · simpa only [norm_mul, norm_pow, unitNorm, one_pow, one_mul] using hy'

#print axioms threeShiftFixedUnitN7
end Q484.MixedSlots
