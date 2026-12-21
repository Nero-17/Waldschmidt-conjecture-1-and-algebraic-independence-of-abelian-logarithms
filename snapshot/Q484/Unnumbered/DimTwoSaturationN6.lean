import Q484.Unnumbered.DimTwoJoinN6

namespace Q484.Unnumbered.DimTwo

/-- Integral points of the rational plane have integral coefficients,
read from the first and third coordinates. -/
theorem saturated_columns {b : ℕ} (hb : 4 ≤ b) (H : ℕ) (x : Fin b → ℤ) :
    (∃ u v : ℚ, ∀ i : Fin b, (x i : ℚ) =
      if i.val = 0 then u else if i.val = 1 then H * u else if i.val = 2 then v else 0) ↔
    ∃! z : ℤ × ℤ, integralColumns b H z = x := by
  constructor
  · rintro ⟨u,v,h⟩
    let z := (x ⟨0, by omega⟩, x ⟨2, by omega⟩)
    have hu : (z.1 : ℚ) = u := by simpa [z] using h ⟨0, by omega⟩
    have hv : (z.2 : ℚ) = v := by simpa [z] using h ⟨2, by omega⟩
    refine ⟨z, ?_, ?_⟩
    · funext i
      apply Int.cast_injective (α := ℚ)
      rw [h i, ← hu, ← hv]
      unfold integralColumns
      split_ifs <;> simp
    · intro y hy
      have hr := recover hb H y
      rw [hy] at hr
      exact hr.symm
  · rintro ⟨z, rfl, _⟩
    refine ⟨(z.1 : ℚ), (z.2 : ℚ), fun i => ?_⟩
    unfold integralColumns
    split_ifs <;> simp

#print axioms saturated_columns
end Q484.Unnumbered.DimTwo
