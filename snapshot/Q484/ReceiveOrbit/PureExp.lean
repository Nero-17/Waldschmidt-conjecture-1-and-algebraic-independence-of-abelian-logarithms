import Q484.MixedFull.MarkedTorusSymbol

namespace Q484.QuantTheta
open Q484.Mixed

variable {d : ℕ}

theorem pureExpMarked (s P L : (Fin d → ℂ) →L[ℂ] ℂ) (u : ℂ) (order : ℕ) :
    (fun z => Complex.exp (P z)) * markedTorusSymbol s L u order =
      markedTorusSymbol s (P + L) u order := by
  funext z
  simp only [Pi.mul_apply, markedTorusSymbol, ContinuousLinearMap.add_apply,
    Complex.exp_add, mul_assoc]

theorem pureExpMarkedRow (f : (Fin d → ℂ) → ℂ)
    (s P L : (Fin d → ℂ) →L[ℂ] ℂ) (u : ℂ) (order : ℕ) :
    f * (fun z => Complex.exp (P z)) * markedTorusSymbol s L u order =
      f * markedTorusSymbol s (P + L) u order := by
  rw [mul_assoc, pureExpMarked]

#print axioms pureExpMarked
#print axioms pureExpMarkedRow
end Q484.QuantTheta
