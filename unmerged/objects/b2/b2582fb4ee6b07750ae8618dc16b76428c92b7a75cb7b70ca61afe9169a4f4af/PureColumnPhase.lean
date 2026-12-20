import Q484.QuantFull.PureColumn
import Q484.ChartPhysical.MixedSourcePhase
namespace Q484.QuantTheta
open Q484.Mixed Q484.Readout Q484.Main Q484.ChartPhysical Q484.CompareFull
open scoped Classical
variable {n dim l m : ℕ} {T : Type} [Fintype T] [DecidableEq T]
    (e : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (w : BoundedFrequency l m)

theorem pureColumnLinear_apply (y : Fin l → ℂ) :
    pureColumnLinear e ιe w y = pureTorusPhase e ιe w y := by
  rw [pureColumnLinear_sum, Fintype.sum_prod_type]
  simp only [pureColumnFreq,pureColumnIndex,Int.cast_neg,pureTorusPhase]

#print axioms pureColumnLinear_apply
end Q484.QuantTheta
