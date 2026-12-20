import Q484.JointCrystal.Entry75ChordSum
import Q484.JointCrystal.Entry75GenericY
import Q484.JointCrystal.Entry75ShortMapped
import Q484.JointCrystal.Entry75Nonconstant
import Q484.JointCrystal.Entry75PullStepMap
import Q484.JointCrystal.Entry75PullStepCoordinates
import Q484.JointCrystal.Entry75PullInduction

namespace Q484.JointCrystal
open Q484.Crystal WeierstrassCurve.Affine
variable {k : Type*} [Field k] [CharZero k] [DecidableEq k] [IsAlgClosed k]
set_option maxHeartbeats 2800000

theorem entry75StepGeometry (E : WeierstrassCurve k) [E.IsElliptic]
    (a : AddMonoid.End E.toAffine.Point) (ns : ∀ n : ℤ, ∃ x, a x ≠ n • x) :
    Entry75PullStep E a := by
  intro inst A n u hu s hs
  letI : Infinite E.toAffine.Point := infinite_affine_points E.toAffine
  letI : CharZero E.toAffine.FunctionField :=
    charZero_of_injective_algebraMap (algebraMap k E.toAffine.FunctionField).injective
  obtain ⟨v, hv⟩ := entry75PullStepSame E a ns A n u hu s hs
  refine ⟨A, v, hv, ?_⟩
  have ne := entry75Nonconstant A a ns n u hu
  have coord := entry75PullStepCoordinates A A a n s hs u v hu hv ne
  obtain ⟨eq, hne, hw, hz⟩ := entry75ShortMapped E.toAffine u v s hs ne coord
  intro p
  rw [transport_generic_short_form]
  exact entry75ChordSum _ _ u v s hs (-E.c₄/48) (-E.c₆/864) eq
    (entry75GenericY E.toAffine) hne hw hz (p.1 + p.2 * (E.b₂/12)) (-p.2)

theorem entry75PullGeometry (E : WeierstrassCurve k) [E.IsElliptic]
    (a : AddMonoid.End E.toAffine.Point) (ns : ∀ n : ℤ, ∃ x, a x ≠ n • x) :
    Entry75PullDiff E a :=
  entry75PullInduction E a (entry75StepGeometry E a ns)

#print axioms entry75PullGeometry
end Q484.JointCrystal

