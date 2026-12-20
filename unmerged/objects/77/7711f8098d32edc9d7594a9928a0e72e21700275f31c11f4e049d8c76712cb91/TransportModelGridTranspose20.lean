import Q484.CrystalFull.TransportModelGridRow20
import Q484.CrystalFull.TransportModelGridLiftUnique20
namespace Q484.CrystalFull
open Q484.Crystal KaehlerDifferential
universe u
theorem pdModelGridTranspose20 {R X U V T : Type u} [CommRing R] [CommRing X]
    [CommRing U] [CommRing V] [CommRing T] [Algebra R X] [Algebra R U]
    {L : Type u} (E : PrimitiveSystem R X U L) (i j : L) (ω : Ω[X⁄R])
    (p : U →+* T) (q : V →+* T) (s t : U) (s' t' a : V)
    (h : p (-E.integral j i ω - t + s) = q (a - t' + s')) :
    p (-E.integral i j ω - s + t) = q (-a - s' + t') := by
  have zero : E.integral i i ω = 0 := by
    have e := E.triangle i i i ω
    exact add_left_cancel (show E.integral i i ω + E.integral i i ω = E.integral i i ω + 0 by
      rw [add_zero]; exact e.symm)
  have rev : E.integral j i ω = -E.integral i j ω := by
    apply add_left_cancel (a := E.integral i j ω)
    rw [← E.triangle,zero,add_neg_cancel]
  rw [rev,neg_neg] at h
  rw [show -E.integral i j ω - s + t = -(E.integral i j ω - t + s) by abel,
      show -a - s' + t' = -(a - t' + s') by abel,map_neg,map_neg,h]
#print axioms pdModelGridTranspose20
end Q484.CrystalFull

