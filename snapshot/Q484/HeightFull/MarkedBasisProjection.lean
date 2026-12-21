import Q484.HeightFull.OrbitShiftPosition
namespace Q484.HeightFull
open Q484.Height Q484.Crystal
theorem markedBasisProjection {I Z B : Type} [LinearOrder I] [Fintype I]
    [AddCommGroup Z] [AddCommGroup B] {N : ℕ} [NeZero N]
    (basis : killedBy N Z ≃+ TorsionCoords I N)
    (β : killedBy N B ≃+ ZMod N × ZMod N)
    (base : Z →+ (I → B))
    (h : ∀ x i, base (basis.symm x).val i = (β.symm (x.1 i)).val) :
    ∀ z, (basis z).1 = coordinateKilledBy N I β (torsionProjection N base z) := by
  intro z
  funext i
  apply β.symm.injective
  apply Subtype.ext
  have hi := h (basis z) i
  rw [basis.symm_apply_apply] at hi
  change (β.symm ((basis z).1 i)).val =
    (β.symm (β ⟨(torsionProjection N base z).val i,
      congrFun (show N • (torsionProjection N base z).val = 0 from
        (torsionProjection N base z).property) i⟩)).val
  rw [β.symm_apply_apply]
  exact hi.symm
#print axioms markedBasisProjection
end Q484.HeightFull
