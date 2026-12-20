import Q484.Crystal.ExceptionAxisObstruction

namespace Q484.Crystal
variable {K : Type} [Field K]
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

/-- Multiplication by centralizers on either side preserves the paired trace. -/
theorem exceptionAxisTrace (A B : M₂) (g l r : M₂ˣ)
    (hl : l.val * A = A * l.val) (hr : r.val * B = B * r.val) :
    (A * (l * g * r).val * B * (l * g * r).inv).trace =
      (A * g.val * B * g.inv).trace := by
  change (A * (l.val * g.val * r.val) * B * (r.inv * (g.inv * l.inv))).trace = _
  rw [← mul_assoc A, ← mul_assoc A, ← hl, mul_assoc _ r.val B, hr]
  simp only [mul_assoc]
  rw [← mul_assoc r.val r.inv, Units.val_inv, one_mul]
  rw [Matrix.trace_mul_comm l.val]
  simp only [mul_assoc, Units.inv_val, mul_one]

#print axioms exceptionAxisTrace
end Q484.Crystal

