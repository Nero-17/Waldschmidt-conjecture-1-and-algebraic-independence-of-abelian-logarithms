import Q484.Crystal.ExceptionNeroFirstVeluDiscDerivative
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

theorem firstVeluDiscScale {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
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
    (avoid : ∀ z, base (data.projC z) ≠ 0 → ∀ t, z + h t ∉ Set.range data.Λ)
    (a S : ℂ) (ha : a ≠ 0) (uniform : ∀ z, base (data.projC z) = other.projC (a*z))
    (hd : ∀ z, data.S z ≠ 0 → HasDerivAt data.ζ (-data.X z) z)
    (hd' : ∀ z, other.S z ≠ 0 → HasDerivAt other.ζ (-other.X z) z)
    (P Q : PeriodPair) (hx : data.X = P.weierstrassP) (hy : other.X = Q.weierstrassP)
    (equiv : (base.ker × P.lattice) ≃ Q.lattice)
    (he : ∀ i w, (equiv (i,w)).val = a * (w.val - h i))
    (h0 : h 0 = 0)
    (hs : S = ∑ i ∈ Finset.univ.erase (0 : base.ker), data.X (h i))
    (z : ℂ) (hz : base (data.projC z) ≠ 0) :
    HasDerivAt (fun w => other.ζ (a*w) - ((∑ i, data.ζ (w + h i)) -
      (∑ i ∈ Finset.univ.erase (0 : base.ker), data.ζ (h i)) + S*w) / a) 0 z := by
  apply firstVeluDiscDerivative data other base h avoid a S ha uniform hd hd' z hz
  rw [hs,hx,hy]
  exact Q484.MixedSlots.firstVeluTraceScale P Q a h equiv he
    (by rw [h0]; exact P.lattice.zero_mem) z

#print axioms firstVeluDiscScale
end Q484.Crystal.NeroFirstCopy
