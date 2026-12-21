import Q484.MixedSlots.ThreeGridBox
import Q484.MixedSlots.ThreeShiftJointBoxN6

namespace Q484.MixedSlots
open Q484.ChartPhysical Q484.Smooth Q484.Arch Q484.Mixed Q484.FourierCut
variable {d N J : ℕ} [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "X" => JetIndex d J × G

theorem threeShiftLedgerPermutation23 {A : Type} (t : G ≃ A)
    (S : (Matrix (Fin d) (Fin d) (ZMod N))ˣ) :
    ∃ π : Equiv.Perm X,
      (∀ i, (π i).1 = i.1 ∧ (π i).2.toAdd = S.val.mulVec i.2.toAdd) ∧
      (∀ i, t (π i).2 = threeGridAction t S (t i.2)) := by
  refine ⟨Equiv.prodCongr (Equiv.refl (JetIndex d J))
    (threeGridAction (Equiv.refl G) S), fun _ => ⟨rfl, rfl⟩, ?_⟩
  intro i
  change t (Multiplicative.ofAdd (S.val.mulVec i.2.toAdd)) =
    t (Multiplicative.ofAdd (S.val.mulVec (t.symm (t i.2)).toAdd))
  rw [Equiv.symm_apply_apply]

#print axioms threeShiftLedgerPermutation23
end Q484.MixedSlots
