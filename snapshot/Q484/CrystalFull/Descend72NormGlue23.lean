import Q484.CrystalFull.Descend72NormFrameN7

namespace Q484.CrystalFull

/-- On an overlap the three determinants change by one unit. Their two
affine ratios agree after any field evaluation where the first is defined. -/
theorem descend72NormGlue23 {R K n : Type*} [CommRing R] [Field K]
    [Fintype n] [DecidableEq n] (L P : (Matrix n n R)ˣ)
    (Z X Y : Matrix n n R) (s : R →+* K) :
    let S : Fin 3 → Matrix n n R := ![Z, X, Y]
    let before := fun i => (S i).det
    let after := fun i => ((L : Matrix n n R) * S i * (P : Matrix n n R)).det
    ∃ d : Rˣ, (∀ i, after i = (d : R) * before i) ∧
      (∀ i j, after i * before j = before i * after j) ∧
      (s (before 0) ≠ 0 → s (after 0) ≠ 0 ∧
        s (after 1) / s (after 0) = s (before 1) / s (before 0) ∧
        s (after 2) / s (after 0) = s (before 2) / s (before 0)) := by
  intro S before after
  obtain ⟨d, scale, cross⟩ := descend72NormFrameN7 L P Z X Y
  have h (i : Fin 3) : after i = (d : R) * before i := scale i
  refine ⟨d, h, cross, ?_⟩
  intro hz
  have hd : s (d : R) ≠ 0 := (d.isUnit.map s).ne_zero
  have ratio (i : Fin 3) :
      s (after i) / s (after 0) = s (before i) / s (before 0) := by
    rw [h i, h 0, map_mul, map_mul, mul_div_mul_left _ _ hd]
  refine ⟨?_, ratio 1, ratio 2⟩
  rw [h 0, map_mul]
  exact mul_ne_zero hd hz

#print axioms descend72NormGlue23
end Q484.CrystalFull
