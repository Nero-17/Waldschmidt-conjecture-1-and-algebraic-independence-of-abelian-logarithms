import Q484.Crystal.ExceptionNeroAffinePoints

open WeierstrassCurve.Affine
namespace Q484.Crystal
variable {L : Type} [Field L] (V : WeierstrassCurve.Affine L) [V.IsElliptic]

theorem exceptionNeroReadCoords (f : V.CoordinateRing →ₐ[L] L)
    (x : V.Point) (hx : x ≠ 0) :
    ((traceAffinePoints V).symm f).val = x ↔
      ∀ b, f (traceRingCoords V b) = affineCoords V x b := by
  let y : {z : V.Point // z ≠ 0} := ⟨x, hx⟩
  have h := traceAffinePoints_coords V y
  constructor
  · intro he
    have he' : (traceAffinePoints V).symm f = y := Subtype.ext he
    have hf := (traceAffinePoints V).symm_apply_eq.mp he'
    rw [hf]
    exact fun b => congrFun h b
  · intro he
    have hf : f = traceAffinePoints V y :=
      traceAffineHomExt V _ _ ((funext he).trans h.symm)
    rw [hf, Equiv.symm_apply_apply]

#print axioms exceptionNeroReadCoords
end Q484.Crystal
