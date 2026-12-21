import Q484.Crystal.TraceEndRing
namespace Q484.Crystal.NeroFirstCopy
open WeierstrassCurve
open scoped TensorProduct
set_option maxHeartbeats 1300000

theorem firstSameArrows {L D : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
    {R : Affine L} [R.IsElliptic] [Ring D]
    (ι : traceEndRing R →+* D) (a j : traceEndRing R)
    (cycl : ∀ x, a.val (a.val x) + a.val x + x = 0)
    (twist : ∀ x, j.val (a.val x) = a.val (a.val (j.val x)))
    (jj : ∀ x, j.val (j.val x) = -x) :
    ι a ^ 2 + ι a + 1 = 0 ∧ ι j * ι a = ι a ^ 2 * ι j ∧ ι j ^ 2 = -1 := by
  have hc : a * a + a + 1 = 0 := by
    apply Subtype.ext
    ext x
    exact cycl x
  have ht : j * a = (a * a) * j := by
    apply Subtype.ext
    ext x
    exact twist x
  have hs : j * j = -1 := by
    apply Subtype.ext
    ext x
    exact jj x
  refine ⟨?_,?_,?_⟩
  · simpa only [map_add, map_mul, map_one, map_zero, pow_two] using congrArg ι hc
  · simpa only [map_mul, pow_two] using congrArg ι ht
  · simpa only [map_mul, map_neg, map_one, pow_two] using congrArg ι hs

#print axioms firstSameArrows
end Q484.Crystal.NeroFirstCopy
