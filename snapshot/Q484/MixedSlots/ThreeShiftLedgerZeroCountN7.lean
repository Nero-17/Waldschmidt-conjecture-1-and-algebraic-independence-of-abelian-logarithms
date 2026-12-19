import Q484.MixedSlots.ThreeShiftLedgerIrregularN7
import Q484.MixedSlots.ThreeGridZeroRegularN7
import Q484.MixedSlots.ThreeGridTowerSlotN7
namespace Q484.MixedSlots
open Q484.ChartPhysical Q484.JointCrystal Q484.Mixed Q484.FourierCut
open scoped Classical

theorem threeShiftLedgerZeroCountN7 {K L A ι : Type} [Fintype ι]
    [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
    {N d : ℕ} [NeZero N] {E : ι → WeierstrassCurve.Affine K}
    (betti : ∀ i, CurveBetti (E i) L)
    (t : Multiplicative (Fin d → ZMod N) ≃ A)
    (slot : ι → Fin 2 ↪ Fin d) :
    let points := threeGridBettiSlotPointN7 betti t slot
    (∀ y i, N • points y i = 0) ∧
    ∃ bad : Finset (Multiplicative (Fin d → ZMod N)),
      bad.card * N^2 ≤ Fintype.card ι * Fintype.card (Multiplicative (Fin d → ZMod N)) ∧
      (∀ x, x ∈ bad ↔ ∃ i, points (t x) i = 0) ∧
      ∀ {J : Type} (reg : J → A → Prop),
        (∀ j y, (∀ i, points y i ≠ 0) ↔ reg j y) →
        ∀ x, x ∉ bad ↔ (∀ i, points (t x) i ≠ 0) ∧ ∀ j, reg j (t x) := by
  intro points
  refine ⟨fun y i => (((betti i).basis N (NeZero.ne N)).symm
    ((t.symm y).toAdd (slot i 0), (t.symm y).toAdd (slot i 1))).property, ?_⟩
  let bad := Finset.univ.filter fun x : Multiplicative (Fin d → ZMod N) =>
    ∃ i, (x.toAdd (slot i 0), x.toAdd (slot i 1)) = 0
  have hb (x : Multiplicative (Fin d → ZMod N)) : x ∈ bad ↔ ∃ i, points (t x) i = 0 := by
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
    apply exists_congr
    intro i
    simp only [points, threeGridBettiSlotPointN7, Equiv.symm_apply_apply]
    let e := ((betti i).basis N (NeZero.ne N)).symm
    constructor
    · intro h
      exact congrArg Subtype.val ((congrArg e h).trans (map_zero e))
    · intro h
      exact e.injective ((show e (x.toAdd (slot i 0), x.toAdd (slot i 1)) = 0
        from Subtype.ext h).trans (map_zero e).symm)
  refine ⟨bad, threeShiftLedgerIrregularN7 (N:=N) slot, hb, ?_⟩
  intro J reg preserve x
  simp only [hb, not_exists]
  constructor
  · intro h
    exact ⟨h, fun j => (preserve j _).mp h⟩
  · exact fun h => h.1

#print axioms threeShiftLedgerZeroCountN7
end Q484.MixedSlots
