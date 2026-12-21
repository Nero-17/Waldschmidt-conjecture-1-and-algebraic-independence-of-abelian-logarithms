import Q484.Crystal.ExceptionNeroFirstPeriodTower

namespace Q484.Crystal.NeroFirstCopy
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height Q484.HeightFull Q484.HeightGrid Q484.Height.MarkedProjectionData
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

theorem firstVeluAvoid {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
    {C : AbelianVariety L} {E : VectorExtension C}
    {e : C.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject C e i ⟶ E.total} {c g₂ : L}
    (data : MarkedArchClassical E e s c g₂)
    {C' : AbelianVariety L} (base : C.pointsOver ℂ →+ C'.pointsOver ℂ)
    [Finite base.ker] :
    Set.Countable {z : ℂ | base (data.projC z) = 0} := by
  choose r hr using data.onto
  refine (Set.countable_range (fun t : base.ker × (ℤ × ℤ) =>
    data.Λ t.2 + r t.1.val)).mono ?_
  intro z hz
  have h : data.projC (z - r (data.projC z)) = 0 := by
    rw [map_sub, hr, sub_self]
  obtain ⟨m,hm⟩ := (data.exactness _).mp h
  refine ⟨(⟨data.projC z,hz⟩,m),?_⟩
  change data.Λ m + r (data.projC z) = z
  rw [hm,sub_add_cancel]

#print axioms firstVeluAvoid
end Q484.Crystal.NeroFirstCopy
