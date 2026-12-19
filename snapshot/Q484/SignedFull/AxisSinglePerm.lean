import Q484.HeightFull.RankArchShift
import Q484.HeightFull.SameCurveAugment

namespace Q484.HeightGrid
open Q484.Upper Q484.Crystal Q484.Height

/-- The receiving shift on the single pure matrix, with both directions
compared on the actual split labels before any chart deletion. -/
theorem axisSinglePerm {I : Type} [LinearOrder I] {d N : ℕ}
    (e : Fin d ≃ SingleCol I (PairIndex I))
    (r : I → ZMod N × ZMod N) (c : PairIndex I → ZMod N)
    (f : ZMod N → (I → ZMod N × ZMod N) → PureCopies (ZMod N) → PairIndex I → ZMod N) :
    let label := fun y : Multiplicative (Fin d → ZMod N) =>
      columnSplit I N ((y.toAdd ∘ e.symm) ∘ collapseCol)
    ∃ π : Equiv.Perm (Multiplicative (Fin d → ZMod N)),
      (∀ y, label (π y) = rankArchShiftLabels r c f (label y)) ∧
      (∀ y, label (π.symm y) = (rankArchShiftLabels r c f).symm (label y)) := by
  intro label
  let read := fun t : MOneCoords I (ZMod N) × PureCopies (ZMod N) =>
    Multiplicative.ofAdd (((columnSplit I N).symm t ∘ selectCol) ∘ e)
  have back (y : Multiplicative (Fin d → ZMod N)) : read (label y) = y := by
    simp [read,label,Function.comp_def,collapse_select]
  have inj := Function.LeftInverse.injective (show Function.LeftInverse read label from back)
  have recover (t : MOneCoords I (ZMod N) × PureCopies (ZMod N))
      (h : t.2.1 = t.2.2) : label (read t) = t := by
    change columnSplit I N _ = t
    apply (columnSplit I N).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    funext i
    change ((columnSplit I N).symm t) (selectCol (e (e.symm (collapseCol i)))) = _
    rw [Equiv.apply_symm_apply]
    cases i with
    | moving a b =>
      rcases t with ⟨t₀,A,B⟩
      change A = B at h
      subst B
      rfl
    | _ => rfl
  let s := rankArchShiftLabels r c f
  have fw (y) : label (read (s (label y))) = s (label y) := recover _ rfl
  have bw (y) : label (read (s.symm (label y))) = s.symm (label y) := recover _ rfl
  refine ⟨{ toFun := fun y => read (s (label y))
            invFun := fun y => read (s.symm (label y))
            left_inv := ?_
            right_inv := ?_ },fw,bw⟩
  · intro y
    apply inj
    rw [bw,fw,Equiv.symm_apply_apply]
  · intro y
    apply inj
    rw [fw,bw,Equiv.apply_symm_apply]

#print axioms axisSinglePerm
end Q484.HeightGrid
