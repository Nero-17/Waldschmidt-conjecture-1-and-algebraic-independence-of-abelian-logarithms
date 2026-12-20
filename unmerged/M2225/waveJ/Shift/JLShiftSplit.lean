import JShiftCard

namespace Q484.Local
open scoped Classical

noncomputable def shiftSplit {k draws : ℕ} (e : Fin k ↪ Fin draws) (Grid : Type) :
    (Fin draws → Grid) ≃ ((Fin k → Grid) × ({j // j ∉ Set.range e} → Grid)) where
  toFun x := (fun i => x (e i), fun j => x j.val)
  invFun p j := if h : j ∈ Set.range e then p.1 (Classical.choose h)
    else p.2 ⟨j, h⟩
  left_inv x := by
    funext j
    change (if h : j ∈ Set.range e then x (e (Classical.choose h))
      else x j) = x j
    split
    · rename_i h
      exact congrArg x (Classical.choose_spec h)
    · rfl
  right_inv p := by
    apply Prod.ext
    · funext i
      have h : e i ∈ Set.range e := ⟨i, rfl⟩
      change (if a : e i ∈ Set.range e then p.1 (Classical.choose a)
        else p.2 ⟨e i, a⟩) = p.1 i
      rw [dif_pos h]
      exact congrArg p.1 (e.injective (Classical.choose_spec h))
    · funext j
      change (if a : j.val ∈ Set.range e then p.1 (Classical.choose a)
        else p.2 ⟨j.val, a⟩) = p.2 j
      rw [dif_neg j.property]

/-- Every test uses the same residual sample type, as required in
fw_incidence_sample, even if the selected coordinates vary. -/
noncomputable def shiftSplitFixed {k draws : ℕ} (e : Fin k ↪ Fin draws) (Grid : Type) :
    (Fin draws → Grid) ≃ ((Fin k → Grid) × (Fin (draws - k) → Grid)) := by
  have hc : Fintype.card {j // j ∉ Set.range e} = draws - k := by
    rw [Fintype.card_subtype_compl (fun j => j ∈ Set.range e)]
    have hr : Fintype.card {j // j ∈ Set.range e} = k := by
      exact (Fintype.card_congr (Equiv.ofInjective e e.injective)).symm.trans
        (Fintype.card_fin k)
    rw [hr, Fintype.card_fin]
  exact (shiftSplit e Grid).trans (Equiv.prodCongr (Equiv.refl _)
    (Equiv.arrowCongr (Fintype.equivFinOfCardEq hc) (Equiv.refl _)))

@[simp] theorem shiftSplitFixed_fst {k draws : ℕ} (e : Fin k ↪ Fin draws)
    {Grid : Type} (x : Fin draws → Grid) (i : Fin k) :
    (shiftSplitFixed e Grid x).1 i = x (e i) := rfl

end Q484.Local
#print axioms Q484.Local.shiftSplitFixed_fst
