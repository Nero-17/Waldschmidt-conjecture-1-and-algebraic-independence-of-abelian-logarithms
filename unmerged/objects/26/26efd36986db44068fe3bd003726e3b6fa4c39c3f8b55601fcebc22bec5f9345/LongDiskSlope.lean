import Q484.HeightFull.VectorDiskDivision
namespace Q484.HeightDisk
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [DecidableEq K] (E : WeierstrassCurve K) [E.IsElliptic]

def longAffineSlope : E.toAffine.Point → E.toAffine.Point → K
  | .some x y _, .some u v _ => E.toAffine.slope x u y v
  | _, _ => 0

def longDiskSlope (P Q : E.toAffine.Point) : K :=
  if P = 0 ∨ Q = 0 ∨ P + Q = 0 then 0 else longAffineSlope E P Q + E.a₁/2

theorem longDiskSlopeLaw {G : Type} [AddCommGroup G]
    (π : G →+ E.toAffine.Point) (b : G → K)
    (law : ∀ a d, π a ≠ 0 → π d ≠ 0 → π a + π d ≠ 0 →
      b (a+d) = b a + b d - (longAffineSlope E (π a) (π d) + E.a₁/2))
    (axis : ∀ a d, π a = 0 ∨ π d = 0 ∨ π a + π d = 0 → b (a+d) = b a + b d)
    (a d : G) : b (a+d) = b a + b d - longDiskSlope E (π a) (π d) := by
  unfold longDiskSlope
  split
  · rename_i h
    rw [sub_zero]
    exact axis a d h
  · rename_i h
    push Not at h
    exact law a d h.1 h.2.1 h.2.2
end
#print axioms longDiskSlopeLaw
end Q484.HeightDisk
