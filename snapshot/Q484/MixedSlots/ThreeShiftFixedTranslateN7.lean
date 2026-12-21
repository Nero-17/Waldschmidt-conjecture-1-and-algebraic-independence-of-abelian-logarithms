import Q484.MixedSlots.ThreeShiftFixedDenN7

namespace Q484.MixedSlots
open Q484.Height Q484.JointCrystal Q484.Crystal.NeroFirstCopy
open scoped Classical
attribute [local instance] jetAdditive

theorem threeShiftFixedTranslateN7 {B V W : Type} {m k d : ℕ} [NeZero (m^k)]
    {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ]
    {curve : B → WeierstrassCurve.Affine K} (β : ∀ i, CurveBetti (curve i) Ω)
    (slot : B → Fin 2 ↪ Fin d)
    {E : V ⊕ W → B → Type} [∀ v i, AddCommGroup (E v i)]
    (place : ∀ v i, WeierstrassCurve.Affine.Point ((curve i).baseChange Ω) →+ E v i)
    (v : V ⊕ W) (i : B) (x y : Multiplicative (Fin d → ZMod (m^k))) (a : E v i) :
    threeShiftBettiReadN7 β place (m^k) v i (threeShiftSlotProjN7 slot i (x+y)) - a =
      threeShiftBettiReadN7 β place (m^k) v i (threeShiftSlotProjN7 slot i y) -
        (a - threeShiftBettiReadN7 β place (m^k) v i (threeShiftSlotProjN7 slot i x)) := by
  rw [map_add, map_add]
  abel

#print axioms threeShiftFixedTranslateN7
end Q484.MixedSlots
