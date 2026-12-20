import Q484.SingleCrystal.ChainAbsoluteHeight
import Q484.HeightFull.AbscissaBaseChangeActual
namespace Q484.HeightFull
open Q484.AddChange
theorem chainAbsoluteHeight (Ω : Type) [Field Ω] [CharZero Ω] :
    ∃ h : Ω → ℝ, (∀ x, 0 ≤ h x) ∧ ∀ (F : Type) [Field F] [NumberField F] (f : F →+* Ω) (x : F),
      h (f x) = affineHeight (fun _ : Unit => x) :=
  chainAbsoluteHeightAux Ω fun {F L} _ _ _ _ _ x => abscissaBaseChange (K:=L) x
#print axioms chainAbsoluteHeight
end Q484.HeightFull
