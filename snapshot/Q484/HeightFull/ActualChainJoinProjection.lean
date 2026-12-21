import Q484.HeightFull.MarkedBasisProjection

namespace Q484.HeightFull
open Q484.Height Q484.Crystal

theorem actualChainJoinProjection {I Z B : Type} [LinearOrder I] [Fintype I]
    [AddCommGroup Z] [AddCommGroup B] {N : ℕ} [NeZero N]
    (basis : killedBy N Z ≃+ TorsionCoords I N)
    (β : killedBy N B ≃+ ZMod N × ZMod N)
    (base : I → Z →+ B)
    (row : ∀ z, (basis z).1 =
      coordinateKilledBy N I β (torsionProjection N (AddMonoidHom.pi base) z)) :
    ∀ z : killedBy N Z, ∀ i, base i z.val = (β.symm ((basis z).1 i)).val := by
  intro z i
  rw [row z]
  let y := torsionProjection N (AddMonoidHom.pi base) z
  change base i z.val = (β.symm (β ⟨y.val i,
    congrFun (show N • y.val = 0 from y.property) i⟩)).val
  rw [β.symm_apply_apply]
  rfl

#print axioms actualChainJoinProjection
end Q484.HeightFull
