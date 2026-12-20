import Q484.HeightFull.ChosenActualShift
import Q484.Height.ColumnLinear

namespace Q484.Height
open Q484.Upper Q484.Crystal
variable {I : Type} [LinearOrder I] {d N : ℕ} [NeZero N]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (ix : Fin d ≃ Col I (PairIndex I))
local notation "G" => Multiplicative (Fin d → ZMod N)

theorem chosenActualShiftAt {V E : Type} [AddCommGroup E]
    {A : V → Type} [∀ v, AddCommGroup (A v)]
    (basis : killedBy N E ≃+ TorsionCoords I N) (Q : E)
    (ι : ∀ v, E →+ A v) (q : ∀ v, A v)
    (hQ : ∀ v, N • ι v Q = N • q v)
    (hs : ∀ v, Function.Surjective (torsionProjection N (ι v))) :
    ∃ shift : V → Equiv.Perm G,
      (∀ v, ∃ T : CoordinateAut (Col I (PairIndex I)) N, shift v = orbitGridPerm ix T) ∧
      ∀ v (y : G),
        let z := columnSplit I N (y.toAdd ∘ ix.symm)
        let w := columnSplit I N ((shift v y).toAdd ∘ ix.symm)
        w.1.1 = z.1.1 ∧ w.2 = z.2 ∧
        ι v (orbitMarkedPoint Q basis (y.toAdd ∘ ix.symm)) =
          w.1.1.val • q v + ι v (basis.symm w.1.2).val := by
  have lift (v : V) : ∃ t : killedBy N E, ι v t.val = ι v Q - q v := by
    obtain ⟨t,ht⟩ := hs v ⟨ι v Q - q v, by
      change N • (ι v Q - q v) = 0
      rw [smul_sub,hQ v,sub_self]⟩
    exact ⟨t,congrArg Subtype.val ht⟩
  choose t ht using lift
  obtain ⟨shift,hshift,h⟩ := chosenActualShift ix basis t
  refine ⟨shift,hshift,?_⟩
  intro v y z w
  obtain ⟨ha,hp,hw⟩ := h v y
  refine ⟨ha,hp,?_⟩
  change ι v (z.1.1.val • Q + (basis.symm z.1.2).val) = _
  rw [ha,hw,map_add,map_nsmul,map_add,map_nsmul,ht v,smul_sub]
  abel
#print axioms chosenActualShiftAt
end Q484.Height
