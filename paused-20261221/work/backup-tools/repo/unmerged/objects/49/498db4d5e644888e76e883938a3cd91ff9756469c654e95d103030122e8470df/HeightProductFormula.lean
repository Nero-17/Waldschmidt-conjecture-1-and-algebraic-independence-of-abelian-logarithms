import Q484.AddChange.Cost

namespace Q484.AddChange

variable {F I : Type*} [Field F] [NumberField F] [Fintype I]

theorem affineHeight_eq_of_one_coord (x : I → F) (a : I) (hx : x a = 1) :
    affineHeight x = Height.logHeight x / Module.finrank ℚ F := by
  unfold affineHeight
  have he : (fun i : Option I => i.elim 1 x) =
      x ∘ (fun i : Option I => i.elim a id) := by
    funext i
    cases i with
    | none => exact hx.symm
    | some j => rfl
  apply congrArg (fun t : ℝ => t / Module.finrank ℚ F)
  apply le_antisymm
  · rw [he]
    exact Height.logHeight_comp_le (fun i : Option I => i.elim a id) x
  · exact Height.logHeight_comp_le (some : I → Option I)
      (fun i : Option I => i.elim 1 x)

theorem affineHeight_eq_of_smul (x y : I → F) (a b : I)
    (hx : x a = 1) (hy : y b = 1) (c : F) (hc : c ≠ 0)
    (h : ∀ i, y i = c * x i) : affineHeight x = affineHeight y := by
  have he : y = c • x := funext h
  rw [affineHeight_eq_of_one_coord x a hx, affineHeight_eq_of_one_coord y b hy,
    he, Height.logHeight_smul_eq_logHeight x hc]

end Q484.AddChange
