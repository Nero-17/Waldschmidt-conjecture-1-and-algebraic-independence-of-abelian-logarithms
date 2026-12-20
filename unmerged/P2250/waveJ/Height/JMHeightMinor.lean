import JLHeightMinor
namespace Q484.AddChange
variable {F I J : Type} [Field F] (w : I × J → F) (a : I) (b : J)
theorem segreMinors_iff_pivot (hab : w (a,b) ≠ 0) :
    (∀ i k j l, w (i,j) * w (k,l) - w (i,l) * w (k,j) = 0) ↔
    (∀ i j, w (i,j) / w (a,b) = (w (i,b) / w (a,b)) * (w (a,j) / w (a,b))) := by
  constructor
  · intro minor i j
    rw [div_mul_div_comm, ← sub_eq_zero.mp (minor i a j b), mul_div_mul_right _ _ hab]
  · intro fact i k j l
    have eq : (w (i,j) / w (a,b)) * (w (k,l) / w (a,b)) = (w (i,l) / w (a,b)) * (w (k,j) / w (a,b)) := by
      rw [fact i j, fact k l, fact i l, fact k j]
      ring
    field_simp [hab] at eq
    exact sub_eq_zero.mpr eq

theorem segrePivotOverlap (hab : w (a,b) ≠ 0) (c : I) (d : J) (hcd : w (c,d) ≠ 0)
    (minor : ∀ i k j l, w (i,j) * w (k,l) - w (i,l) * w (k,j) = 0) :
    w (c,b) ≠ 0 ∧ w (a,d) ≠ 0 ∧
    (∀ i, w (i,d) / w (c,d) = (w (i,b) / w (a,b)) / (w (c,b) / w (a,b))) ∧
    (∀ j, w (c,j) / w (c,d) = (w (a,j) / w (a,b)) / (w (a,d) / w (a,b))) := by
  have nz : w (c,b) * w (a,d) ≠ 0 := by
    rw [← sub_eq_zero.mp (minor c a d b)]
    exact mul_ne_zero hcd hab
  have hcb := left_ne_zero_of_mul nz
  have had := right_ne_zero_of_mul nz
  refine ⟨hcb,had,?_,?_⟩
  · intro i
    have h := sub_eq_zero.mp (minor i c d b)
    field_simp [hab,hcd,hcb]
    all_goals first | exact h | exact h.symm | linear_combination h
  · intro j
    have h := sub_eq_zero.mp (minor c a j d)
    field_simp [hab,hcd,had]
    all_goals first | exact h | exact h.symm | linear_combination h
end Q484.AddChange
