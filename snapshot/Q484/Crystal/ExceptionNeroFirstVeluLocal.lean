import Q484.Crystal.ExceptionNeroFirstVeluDiscrete
import Q484.MixedSlots.FirstPeriodVeluPer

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

theorem firstVeluLocal {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
    {C : AbelianVariety L} {E : VectorExtension C}
    {e : C.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject C e i ⟶ E.total} {c g₂ : L}
    (data : MarkedArchClassical E e s c g₂)
    {C' : AbelianVariety L} {E' : VectorExtension C'}
    {e' : C'.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e']
    {s' : ∀ i, standardObject C' e' i ⟶ E'.total} {c' g₂' : L}
    (other : MarkedArchClassical E' e' s' c' g₂')
    (f : E.ambientPoints ℂ →+ E'.ambientPoints ℂ)
    (df : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ))
    (u : ℂ × ℂ → ℂ × ℂ) (hu : u 0 = 0)
    (hd : HasFDerivAt u df.toContinuousLinearMap 0)
    (lift : ∀ᶠ v in 𝓝 (0 : ℂ × ℂ), other.expV (u v) = f (data.expV v)) :
    ∀ z, data.expV z = 0 → other.expV (df z) = 0 :=
  firstPeriodVeluPer data.expV other.expV f df u hu hd (firstVeluDiscrete other) lift

#print axioms firstVeluLocal
end Q484.Crystal.NeroFirstCopy
