import Q484.MixedSlots.ThreeShiftSlotOrderN7
import Q484.MixedSlots.ThreeGridTowerSlotN7

namespace Q484.MixedSlots
open Q484.Height Q484.JointCrystal Q484.ChartPhysical Q484.Crystal
attribute [local instance] jetAdditive

theorem threeShiftLedgerAddMulN7 {m k d : ℕ} [NeZero (m^k)]
    (x y : Multiplicative (Fin d → ZMod (m^k))) : x + y = x * y := rfl

theorem threeShiftLedgerSamePointN7 {K Ω A ι : Type} [Field K] [Field Ω]
    [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ]
    {m k d : ℕ} [NeZero (m^k)] {curve : ι → WeierstrassCurve.Affine K}
    (β : ∀ i, CurveBetti (curve i) Ω)
    (t : Multiplicative (Fin d → ZMod (m^k)) ≃ A)
    (slot : ι → Fin 2 ↪ Fin d)
    (x y : Multiplicative (Fin d → ZMod (m^k))) (i : ι) :
    threeGridBettiSlotPointN7 β t slot (t (x*y)) i =
      let z := threeShiftSlotProjN7 (m:=m) (k:=k) slot i (x+y)
      (((β i).basis (m^k) (NeZero.ne _)).symm (z 0, z 1)).val := by
  unfold threeGridBettiSlotPointN7
  rw [Equiv.symm_apply_apply, threeShiftLedgerAddMulN7] <;> rfl

theorem threeShiftLedgerSameKeptN7 {K Ω A ι : Type} [Field K] [Field Ω]
    [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ]
    {m k d : ℕ} [NeZero (m^k)] {curve : ι → WeierstrassCurve.Affine K}
    (β : ∀ i, CurveBetti (curve i) Ω)
    (t : Multiplicative (Fin d → ZMod (m^k)) ≃ A)
    (slot : ι → Fin 2 ↪ Fin d)
    (x : Multiplicative (Fin d → ZMod (m^k)))
    (kept : Finset (Multiplicative (Fin d → ZMod (m^k)))) :
    let T := fun (g : Multiplicative (Fin d → ZMod (m^k))) (i : ι) =>
      let z := threeShiftSlotProjN7 (m:=m) (k:=k) slot i g
      (((β i).basis (m^k) (NeZero.ne _)).symm (z 0,z 1)).val
    (∀ y ∈ kept, ∀ i, T (x+y) i ≠ 0) →
    ∀ y ∈ kept, ∀ i, threeGridBettiSlotPointN7 β t slot (t (x*y)) i ≠ 0 := by
  intro T h y hy i
  rw [threeShiftLedgerSamePointN7 β t slot x y i]
  exact h y hy i

#print axioms threeShiftLedgerAddMulN7
#print axioms threeShiftLedgerSamePointN7
#print axioms threeShiftLedgerSameKeptN7
end Q484.MixedSlots
