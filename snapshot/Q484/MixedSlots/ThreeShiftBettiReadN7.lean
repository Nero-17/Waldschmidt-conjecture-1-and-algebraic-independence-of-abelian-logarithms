import Q484.JointCrystal.CurvePureTower

namespace Q484.MixedSlots
open Q484.Height Q484.JointCrystal WeierstrassCurve.Affine
noncomputable section
variable {K Ω V W L : Type} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq Ω]
  [Algebra Ω ℂ] {C : L → WeierstrassCurve.Affine K} (b : ∀ l, CurveBetti (C l) Ω)
  {E : V ⊕ W → L → Type} [∀ v l, AddCommGroup (E v l)]
  (place : ∀ v l, Point ((C l).baseChange Ω) →+ E v l)
  (N : ℕ) [NeZero N]

def threeShiftBettiReadN7 (v : V ⊕ W) (l : L) : (Fin 2 → ZMod N) →+ E v l where
  toFun x := place v l (((b l).basis N (NeZero.ne N)).symm (x 0,x 1)).val
  map_zero' := by
    change place v l (((b l).basis N (NeZero.ne N)).symm 0).val = 0
    rw [map_zero]
    exact map_zero (place v l)
  map_add' x y := by
    change place v l (((b l).basis N (NeZero.ne N)).symm ((x 0,x 1) + (y 0,y 1))).val = _
    rw [map_add]
    exact map_add (place v l) _ _

theorem threeShiftBettiReadInjN7 (h : ∀ v l, Function.Injective (place v l)) :
    ∀ v l, Function.Injective (threeShiftBettiReadN7 b place N v l) := by
  intro v l x y he
  have ht : ((b l).basis N (NeZero.ne N)).symm (x 0,x 1) =
      ((b l).basis N (NeZero.ne N)).symm (y 0,y 1) := Subtype.ext (h v l he)
  have ha := ((b l).basis N (NeZero.ne N)).symm.injective ht
  funext i
  fin_cases i
  · exact congrArg Prod.fst ha
  · exact congrArg Prod.snd ha

#print axioms threeShiftBettiReadInjN7
end
end Q484.MixedSlots
