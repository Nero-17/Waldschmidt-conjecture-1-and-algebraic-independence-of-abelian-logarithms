import JWTreeRepresent
import JVTreeCompact
import JUTreeFree

namespace Q484.Curve
open Q484.Geometry Q484.JTreeDescent
open scoped CategoryTheory.MonObj

theorem represented_compact_two_branch
    {k F C : Type} [Field k] [Field F] [Field C]
    [Algebra k F] [Algebra k C] [Algebra F C] [IsScalarTower k F C]
    [IsAlgClosed F] {R : Type*} [CommRing R] [Algebra k R] [Module.Finite k R]
    (B : AbelianVariety k)
    (points : {y : B.pointsOver F // (2 : ℕ) • y = 0} ≃ (R →ₐ[k] F))
    (complexPoints : {z : B.pointsOver C // (2 : ℕ) • z = 0} ≃ (R →ₐ[k] C))
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    [TopologicalSpace V] [NoncompactSpace V]
    [TopologicalSpace (B.pointsOver C)] [CompactSpace (B.pointsOver C)]
    (expMap : V →+ B.pointsOver C) [Module.Finite ℤ expMap.ker]
    (hc : Continuous expMap) (ho : IsOpenMap expMap)
    (hs : Function.Surjective expMap) :
    ∃ y : B.pointsOver F, y ≠ 0 ∧ (2 : ℕ) • y = 0 := by
  letI : Module.Free ℤ expMap.ker := period_kernel_free expMap
  exact represented_two_descent B points complexPoints
    (compact_quotient_two_point expMap hc ho hs)

end Q484.Curve
