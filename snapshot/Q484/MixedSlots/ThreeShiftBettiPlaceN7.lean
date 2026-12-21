import Q484.MixedSlots.ThreeShiftBettiReadN7

namespace Q484.MixedSlots
open Q484.JointCrystal WeierstrassCurve.Affine
noncomputable section
variable {K Ω V W L : Type} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq Ω]
  [Algebra Ω ℂ] {C : L → WeierstrassCurve.Affine K} (b : ∀ l, CurveBetti (C l) Ω)
  {M : V ⊕ W → Type} [∀ v, Field (M v)] [∀ v, Algebra K (M v)]
  [∀ v, DecidableEq (M v)] (j : ∀ v, Ω →ₐ[K] M v) (N : ℕ) [NeZero N]

def threeShiftBettiPlaceN7 (v : V ⊕ W) (l : L) :
    (Fin 2 → ZMod N) →+ Point ((C l).baseChange (M v)) :=
  threeShiftBettiReadN7 (E := fun v l => Point ((C l).baseChange (M v)))
    b (fun v l => Point.map (W' := C l) (j v)) N v l

theorem threeShiftBettiPlaceInjN7 :
    ∀ v l, Function.Injective (threeShiftBettiPlaceN7 b j N v l) :=
  threeShiftBettiReadInjN7 (E := fun v l => Point ((C l).baseChange (M v)))
    b (fun v l => Point.map (W' := C l) (j v)) N
    (fun v l => Point.map_injective (W' := C l) (j v))

#print axioms threeShiftBettiPlaceInjN7
end
end Q484.MixedSlots
