import Q484.HeightFull.MarkedArchClassical
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
variable {L : Type} [Field L] [NumberField L] {A : AbelianVariety L}
    {E : VectorExtension A} {e : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject A e i ⟶ E.total} [Algebra L ℂ] {c g₂ : L}

theorem MarkedArchClassical.chartAdd (data : MarkedArchClassical E e s c g₂)
    (u v : ℂ) (hv : data.S v ≠ 0) (hu : data.S u ≠ 0)
    (hs : data.S (u + v) ≠ 0) (hx : data.X u - data.X v ≠ 0) :
    data.ζ (u+v) - data.ζ u =
      data.ζ v + (data.Y u - data.Y v)/(2*(data.X u-data.X v)) := by
  rw [← (eq_div_iff (mul_ne_zero two_ne_zero hx)).mpr
    (data.disc.cross (by trivial) (by trivial) hu hv hs)]
  exact (add_sub_cancel _ _).symm

#print axioms MarkedArchClassical.chartAdd
end Q484.HeightFull
