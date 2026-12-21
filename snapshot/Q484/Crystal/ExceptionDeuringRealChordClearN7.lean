import Q484.Crystal.ExceptionDeuringRealChordEvalN7

open WeierstrassCurve.Affine
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 2000000

theorem firstDeuringRealChordClearN7 {B : Type} [CommRing B]
    (E : WeierstrassCurve.Affine B) (x y u v s : B)
    (hs : s * (x - u) = y - v) :
    (E.addX x u s + E.a₂ + x + u) * (x - u)^2 =
      (y - v)^2 + E.a₁ * (y - v) * (x - u) ∧
    (E.addY x u y s + y + E.a₁ * E.addX x u s + E.a₃) * (x - u) =
      (y - v) * (x - E.addX x u s) := by
  rw [← hs]
  constructor
  · rw [addX]
    ring
  · rw [addY,negAddY,negY]
    ring

theorem firstDeuringRealChordClearReadN7 {L B : Type}
    [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
    (V : WeierstrassCurve.Affine L) [V.IsElliptic] [Infinite V.Point]
    [CommRing B] [Algebra L B] (l r m : V.CoordinateRing →ₐ[L] B)
    (hd : IsUnit (l (traceRingCoords V false) - r (traceRingCoords V false))) :
    let X := traceRingCoords V false
    let Y := traceRingCoords V true
    let s := (l Y - r Y) * (↑(hd.unit⁻¹) : B)
    m X = (V.map (algebraMap L B)).addX (l X) (r X) s →
    m Y = (V.map (algebraMap L B)).addY (l X) (r X) (l Y) s →
    ∀ (f : B →ₐ[L] L) {x y u v : L},
      (f.comp l) X = x → (f.comp l) Y = y →
      (f.comp r) X = u → (f.comp r) Y = v → x ≠ u →
      (f.comp m) X = V.addX x u ((y - v) / (x - u)) ∧
      (f.comp m) Y = V.addY x u y ((y - v) / (x - u)) := by
  intro X Y s hx hy
  have hs : s * (l X - r X) = l Y - r Y := by
    have hInv : (↑(hd.unit⁻¹) : B) * (l X - r X) = 1 :=
      (congrArg (fun z : B => (↑(hd.unit⁻¹) : B) * z) hd.unit_spec.symm).trans
        (Units.inv_mul hd.unit)
    unfold s
    rw [mul_assoc,hInv,mul_one]
  obtain ⟨ex,ey⟩ := firstDeuringRealChordClearN7 (V.map (algebraMap L B))
    (l X) (l Y) (r X) (r Y) s hs
  rw [← hx] at ex
  rw [← hx,← hy] at ey
  exact firstDeuringRealChordDReadN7 V l r m ex ey

#print axioms firstDeuringRealChordClearN7
#print axioms firstDeuringRealChordClearReadN7
end Q484.Crystal.NeroFirstCopy
