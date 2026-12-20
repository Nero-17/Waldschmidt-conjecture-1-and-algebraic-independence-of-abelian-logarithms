import Q484.MixedSlots.FirstVeluTraceCosets
import Q484.Crystal.ExceptionNeroFirstVeluDiscScale
import Q484.MixedSlots.FirstVeluTraceScale
open scoped PeriodPair
namespace Q484.Crystal.NeroFirstCopy
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height Q484.HeightFull Q484.HeightGrid Q484.Height.MarkedProjectionData
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192

theorem firstVeluScaleActual {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
    {C : AbelianVariety L} {E : VectorExtension C}
    {e : C.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject C e i ⟶ E.total} {c g₂ : L}
    (data : MarkedArchClassical E e s c g₂)
    {C' : AbelianVariety L}
    {E' : VectorExtension C'} {e' : C'.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e']
    {s' : ∀ i, standardObject C' e' i ⟶ E'.total} {c' g₂' : L}
    (other : MarkedArchClassical E' e' s' c' g₂')
    (base : C.pointsOver ℂ →+ C'.pointsOver ℂ) [Fintype base.ker] [DecidableEq base.ker]
    (h : base.ker → ℂ)
    (hh : ∀ t, data.projC (h t) = t.val)
    (a : ℂ) (ha : a ≠ 0) (uniform : ∀ z, base (data.projC z) = other.projC (a*z))
    (P Q : PeriodPair) (hx : data.X = P.weierstrassP) (hy : other.X = Q.weierstrassP)
    (hp : Set.range data.Λ = (P.lattice : Set ℂ))
    (hq : Set.range other.Λ = (Q.lattice : Set ℂ)) (z : ℂ) :
    other.X (a*z) = ((∑ i, data.X (z+h i)) -
      ∑ i ∈ Finset.univ.erase (0 : base.ker), data.X (h i)) / a^2 := by
  have ker (w : ℂ) : data.projC w = 0 ↔ w ∈ P.lattice := by
    rw [data.exactness]
    change w ∈ Set.range data.Λ ↔ w ∈ (P.lattice : Set ℂ)
    rw [hp]
  have wide (w : ℂ) :
      data.projC w ∈ base.ker.map (AddMonoidHom.id (C.pointsOver ℂ)) ↔ a*w ∈ Q.lattice := by
    have mem : data.projC w ∈ base.ker.map (AddMonoidHom.id (C.pointsOver ℂ)) ↔
        base (data.projC w) = 0 := by
      constructor
      · rintro ⟨v,hv,he⟩
        change v = data.projC w at he
        rw [← he]
        exact hv
      · exact fun hv => ⟨_,hv,rfl⟩
    rw [mem,uniform,other.exactness]
    change a*w ∈ Set.range other.Λ ↔ a*w ∈ (Q.lattice : Set ℂ)
    rw [hq]
  obtain ⟨h0,equiv,he⟩ := Q484.MixedSlots.firstVeluTraceCosets P Q a ha data.projC ker
    base.ker (AddMonoidHom.id (C.pointsOver ℂ)) (fun _ _ he => he) wide h hh
  rw [hx,hy]
  exact Q484.MixedSlots.firstVeluTraceScale P Q a h equiv he h0 z

#print axioms firstVeluScaleActual
end Q484.Crystal.NeroFirstCopy
