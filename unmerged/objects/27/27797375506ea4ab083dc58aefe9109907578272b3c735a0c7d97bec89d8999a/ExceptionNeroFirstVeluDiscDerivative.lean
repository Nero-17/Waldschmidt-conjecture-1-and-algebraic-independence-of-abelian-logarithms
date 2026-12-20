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

theorem firstVeluDiscDerivative {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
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
    (z : ℂ) (hz : base (data.projC z) ≠ 0)
    (trace : other.X (a*z) = ((∑ i, data.X (z + h i)) - S) / a^2) :
    HasDerivAt (fun w => other.ζ (a*w) - ((∑ i, data.ζ (w + h i)) -
      (∑ i ∈ Finset.univ.erase (0 : base.ker), data.ζ (h i)) + S*w) / a) 0 z := by
  refine firstVeluTraceDerivative h data.ζ other.ζ data.X other.X a S ha z ?_ ?_ trace
  · intro i
    exact hd _ (fun he => avoid z hz i ((data.exactness _).mp ((data.hz _).mp he)))
  · apply hd'
    intro he
    exact hz ((uniform z).trans ((other.hz _).mp he))

#print axioms firstVeluDiscDerivative
end Q484.Crystal.NeroFirstCopy
