import Q484.Crystal.TwoChartPrimitive
import Q484.Crystal.PDChartComparison
namespace Q484.Crystal.NeroFirstCopy
open KaehlerDifferential
universe u
variable {R : Type*} [CommRing R] {B C T : Type u}
  [CommRing B] [CommRing C] [CommRing T]
  [Algebra R B] [Algebra R C] [Algebra R T]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]
  {L M J : Type*}
set_option maxHeartbeats 3200000 in
theorem firstPDLocalNatural (P : PDCoordinate R B) (Q : PDCoordinate R C) (S : PDCoordinate R T)
    (F : PrimitiveCover R B C T B C T L M J) (i : L) (j : M)
    (u : (pdChartSquare P Q S).H1 →ₗ[R] (pdChartSquare P Q S).H1)
    (a : (pdNormalized P.deriv × pdNormalized Q.deriv) × T →ₗ[R]
      (pdNormalized P.deriv × pdNormalized Q.deriv) × T)
    (hu : ∀ z : LinearMap.ker (pdChartSquare P Q S).next, ∃ w : LinearMap.ker (pdChartSquare P Q S).next,
      w.val = a z.val ∧ u (Submodule.Quotient.mk z) = Submodule.Quotient.mk w)
    (l : LinearMap.ker (pdChartSquare P Q S).next → B)
    (r : LinearMap.ker (pdChartSquare P Q S).next → C)
    (localSq : ∀ z : LinearMap.ker (pdChartSquare P Q S).next,
      let y := F.oneMap i j ((P.forms z.val.1.1,Q.forms z.val.1.2),z.val.2)
      (P.forms (a z.val).1.1 - y.1.1 = D R B (l z)) ∧
      (Q.forms (a z.val).1.2 - y.1.2 = D R C (r z)) ∧
      ((a z.val).2 - y.2 = algebraMap B T (l z) - algebraMap C T (r z)))
    (k : L) (m : M) (x : (pdChartSquare P Q S).H1) :
    pdChartEquiv P Q S (u x) = F.classes k m (pdChartEquiv P Q S x) := by
  refine F.compare_classes (pdChartComparison P Q S) u a hu i j ?_ k m x
  intro z
  obtain ⟨hl,hr,ht⟩ := localSq z
  exact ⟨(l z,r z),Prod.ext (Prod.ext hl hr) ht⟩
#print axioms firstPDLocalNatural
end Q484.Crystal.NeroFirstCopy