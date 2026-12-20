import Q484.MixedSlots.ThreeShiftCoordinateSampleN7
import Q484.MixedSlots.ThreeShiftJointCostN6

namespace Q484.MixedSlots
attribute [local instance] jetAdditive
variable {B : Type} {m k d : ℕ} [NeZero (m^k)]

def threeShiftSlotProjN7 (slot : B → Fin 2 ↪ Fin d) (b : B) :
    Multiplicative (Fin d → ZMod (m^k)) →+ (Fin 2 → ZMod (m^k)) where
  toFun x i := x.toAdd (slot b i)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem threeShiftSlotOrderN7 (slot : B → Fin 2 ↪ Fin d) (b : B) :
    addOrderOf (threeShiftSlotProjN7 (m:=m) (k:=k) slot b
      (Multiplicative.ofAdd (1 : Fin d → ZMod (m^k)))) = m^k := by
  let f : (Fin 2 → ZMod (m^k)) →+ ZMod (m^k) :=
    { toFun := fun y => y 0
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine threeShiftCoordinateOrderN7 f _ rfl ?_
  funext i
  change (m^k) • (1 : ZMod (m^k)) = 0
  rw [nsmul_eq_mul,mul_one]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)

#print axioms threeShiftSlotOrderN7
end Q484.MixedSlots
