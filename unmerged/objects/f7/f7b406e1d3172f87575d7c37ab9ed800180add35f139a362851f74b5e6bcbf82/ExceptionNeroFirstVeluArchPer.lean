import Q484.Crystal.ExceptionNeroFirstVeluScaleArch
import Q484.Crystal.ExceptionNeroFirstVeluFourLift
import Q484.Crystal.ExceptionNeroFirstVeluTraceFourDF
import Q484.Crystal.ExceptionNeroFirstVeluMatrixLift

namespace Q484.Crystal.NeroFirstCopy
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height Q484.HeightFull Q484.HeightGrid Q484.Height.MarkedProjectionData
open Filter Topology Q484.MixedSlots
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192

theorem firstVeluArchPer {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
    {C : AbelianVariety L} {E : VectorExtension C}
    {e : C.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject C e i ⟶ E.total} {c g₂ : L}
    (data : MarkedArchClassical E e s c g₂)
    {C' : AbelianVariety L} {E' : VectorExtension C'}
    {e' : C'.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e']
    {s' : ∀ i, standardObject C' e' i ⟶ E'.total} {c' g₂' : L}
    (other : MarkedArchClassical E' e' s' c' g₂')
    (j : Fin 4)
    (base : C.pointsOver ℂ →+ C'.pointsOver ℂ)
    (q : ℂ) (hq : base (data.projC q) ≠ 0)
    [Fintype base.ker] [DecidableEq base.ker]
    (a S : L) (ha : a ≠ 0)
    (uniform : ∀ z, base (data.projC z) = other.projC (algebraMap L ℂ a*z))
    (hd : ∀ z, data.S z ≠ 0 → HasDerivAt data.ζ (-data.X z) z)
    (hd' : ∀ z, other.S z ≠ 0 → HasDerivAt other.ζ (-other.X z) z)
    (ho : 0 < (data.periods.a / data.periods.b).im)
    (hx : data.X = FW.wp data.periods)
    (ho' : 0 < (other.periods.a / other.periods.b).im)
    (hx' : other.X = FW.wp other.periods)
    (sum : ∀ h : base.ker → ℂ, h 0 = 0 → (∀ t, data.projC (h t) = t.val) →
      (∑ i ∈ Finset.univ.erase (0 : base.ker), data.X (h i)) = algebraMap L ℂ S) :
    ∀ z, data.expV z = 0 → other.expV (firstPeriodVeluDF (firstVeluMatrixLift j a S
      (Nat.card base.ker : L)) (firstQuotientScale j) z) = 0 := by
  refine firstVeluFourLift data other j base q hq a S ha uniform hd hd' ?_
  intro h h0 hh _ z _ _
  rw [← sum h h0 hh]
  exact firstVeluScaleArch data other base h hh (algebraMap L ℂ a)
    ((map_ne_zero (algebraMap L ℂ)).mpr ha) uniform ho hx ho' hx' z

#print axioms firstVeluArchPer
end Q484.Crystal.NeroFirstCopy
