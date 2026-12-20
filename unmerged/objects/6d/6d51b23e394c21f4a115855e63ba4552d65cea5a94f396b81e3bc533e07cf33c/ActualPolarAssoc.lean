import Q484.HeightFull.SigmaChordFormula
namespace Q484.HeightFull
open Q484.Height Q484.HeightGrid
variable {S A X Y ζ : ℂ → ℂ}

theorem actualPolarAssoc (d : SlopeDisc S A X Y ζ ⊤)
    (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (u v w a b c : ℂ) (hu : S u ≠ 0) (hv : S v ≠ 0) (hw : S w ≠ 0)
    (huv : S (u+v) ≠ 0) (hvw : S (v+w) ≠ 0) (ht : S (u+v+w) ≠ 0) :
    (a+b-coverSlope X Y u v)+c-coverSlope X Y (u+v) w =
      a+(b+c-coverSlope X Y v w)-coverSlope X Y u (v+w) := by
  rw [coverSlope_eq d simple u v hu hv huv, coverSlope_eq d simple (u+v) w huv hw ht,
    coverSlope_eq d simple v w hv hw hvw,
    coverSlope_eq d simple u (v+w) hu hvw (by rwa [← add_assoc]), add_assoc u v w]
  ring

theorem actualPolarComm (d : SlopeDisc S A X Y ζ ⊤)
    (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (u v a b : ℂ) (hu : S u ≠ 0) (hv : S v ≠ 0) (huv : S (u+v) ≠ 0) :
    a+b-coverSlope X Y u v = b+a-coverSlope X Y v u := by
  rw [coverSlope_eq d simple u v hu hv huv,
    coverSlope_eq d simple v u hv hu (by rwa [add_comm v u]), add_comm v u]
  ring

#print axioms actualPolarAssoc
#print axioms actualPolarComm
end Q484.HeightFull
