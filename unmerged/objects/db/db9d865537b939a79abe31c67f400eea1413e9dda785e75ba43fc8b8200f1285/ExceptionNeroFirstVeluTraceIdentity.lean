import Q484.Crystal.ExceptionNeroFirstVeluDiscDerivative
import Q484.Crystal.ExceptionNeroFirstVeluTraceRegular
import Q484.MixedSlots.FirstVeluDiscLimit
import Q484.Crystal.ExceptionNeroFirstVeluTraceDerivative
import Q484.Crystal.ExceptionNeroFirstPeriodTower

namespace Q484.Crystal.NeroFirstCopy
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height Q484.HeightFull Q484.HeightGrid Q484.Height.MarkedProjectionData
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192

theorem firstVeluTraceIdentity {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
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
    (h0 : h 0 = 0) (off : ∀ t, t ≠ 0 → h t ∉ Set.range data.Λ)
    (trace : ∀ z, base (data.projC z) ≠ 0 →
      other.X (a*z) = ((∑ i, data.X (z+h i)) - S) / a^2) :
    ∀ z, base (data.projC z) ≠ 0 →
      other.ζ (a*z) - ((∑ i, data.ζ (z+h i)) -
        (∑ i ∈ Finset.univ.erase (0:base.ker), data.ζ (h i)) + S*z)/a = 0 := by
  have lim := firstVeluDiscLimit data.h data.disc other.h other.disc
    (fun z => (data.hz z).trans (data.exactness z)) h h0 off a S ha
  intro z hz
  refine firstVeluTraceRegular other a ha _ ?_ lim z (by rwa [← uniform])
  intro x hx
  rw [← uniform] at hx
  exact firstVeluDiscDerivative data other base h avoid a S ha uniform hd hd' x hx (trace x hx)

#print axioms firstVeluTraceIdentity
end Q484.Crystal.NeroFirstCopy
