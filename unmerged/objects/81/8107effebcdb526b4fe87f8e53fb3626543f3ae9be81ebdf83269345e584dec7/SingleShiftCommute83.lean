import Q484.SignedFull.AxisSinglePerm

namespace Q484.HeightGrid
open Q484.Upper Q484.Crystal Q484.Height

theorem rank83SingleShiftCommute {I : Type} [LinearOrder I] {D d N : ℕ}
    (idx : Fin D ≃ Col I (PairIndex I)) (e : Fin d ≃ SingleCol I (PairIndex I))
    (rr : I → ZMod N × ZMod N) (c : PairIndex I → ZMod N)
    (f : ZMod N → (I → ZMod N × ZMod N) → PureCopies (ZMod N) → PairIndex I → ZMod N) :
    let π := e.symm ∘ collapseCol ∘ idx
    let lift := fun y : Multiplicative (Fin d → ZMod N) => Multiplicative.ofAdd (y.toAdd ∘ π)
    ∃ shift : Equiv.Perm (Multiplicative (Fin d → ZMod N)),
      (∀ y, lift (shift y) = rankArchShift idx rr c f (lift y)) ∧
      ∀ y, lift (shift.symm y) = (rankArchShift idx rr c f).symm (lift y) := by
  intro π lift
  obtain ⟨shift,fw,_⟩ := axisSinglePerm e rr c f
  have hl (y) : rankArchLabels idx (lift y) =
      columnSplit I N ((y.toAdd ∘ e.symm) ∘ collapseCol) := by
    change columnSplit I N ((lift y).toAdd ∘ idx.symm) = _
    simp [lift,π,Function.comp_def]
  have hs (y) : lift (shift y) = rankArchShift idx rr c f (lift y) := by
    apply (rankArchLabels idx).injective
    refine (hl (shift y)).trans ((fw y).trans ?_)
    change _ = rankArchLabels idx ((rankArchLabels idx).symm
      (rankArchShiftLabels rr c f (rankArchLabels idx (lift y))))
    rw [Equiv.apply_symm_apply,hl]
  refine ⟨shift,hs,fun y => ?_⟩
  apply (rankArchShift idx rr c f).injective
  rw [← hs,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
#print axioms rank83SingleShiftCommute
end Q484.HeightGrid
